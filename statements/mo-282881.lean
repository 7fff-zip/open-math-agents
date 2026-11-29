import Mathlib

/-!
# The largest eigenvalue of a binary matrix with given density

Source: https://mathoverflow.net/questions/282881 (CC BY-SA 3.0)

Question. Find the largest eigenvalue of an `n × n` binary matrix of density `p`, i.e. with
`p n²` ones and `(1 - p) n²` zeros.

`main` answers it: if the matrix has `k = p n²` ones, every eigenvalue `z` (real or complex)
satisfies `|z| ≤ √k = n √p`, and this bound is the exact maximum whenever `k` is a perfect
square `m²` (`0 < m ≤ n`): some binary matrix with exactly `m²` ones has the eigenvalue `m`.

Translation choices:
* a binary matrix is a real matrix `A : Matrix (Fin n) (Fin n) ℝ` with every entry `0` or `1`;
* the number of ones is the number of index pairs `(i, j)` with `A i j = 1`;
* eigenvalues are the complex roots of the characteristic polynomial of `A` (viewed over `ℂ`),
  and "largest" is measured by absolute value (for these nonnegative matrices the Perron root is
  real and equals the spectral radius).
-/

namespace OMA.S_mo_282881

/-- The number of entries equal to `1`. -/
noncomputable def numOnes {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => A p.1 p.2 = 1)).card

/-- `z` is a (complex) eigenvalue of the real matrix `A`. -/
def IsEigenvalue {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) : Prop :=
  (A.map (fun x : ℝ => (x : ℂ))).charpoly.eval z = 0

theorem main : ∀ n k : ℕ,
    (∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j = 0 ∨ A i j = 1) → numOnes A = k →
      ∀ z : ℂ, IsEigenvalue A z → ‖z‖ ≤ Real.sqrt k) ∧
    (∀ m : ℕ, 0 < m → m ≤ n → k = m ^ 2 →
      ∃ A : Matrix (Fin n) (Fin n) ℝ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧ numOnes A = k ∧
        IsEigenvalue A (m : ℂ)) := by
  sorry

end OMA.S_mo_282881
