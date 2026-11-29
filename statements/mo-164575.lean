import Mathlib

/-! A prescribed diagonal sum yields a trace-average lower bound on
the spectral abscissa, but gives no upper bound even for the fixed
symmetric tridiagonal matrix with off-diagonal entries one and
eigenvalues minus one and one. -/
namespace OMA.S_mo_164575
open Matrix

def base : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

theorem main :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℝ) (L : ℝ),
      (∀ z ∈ (A + diagonal (fun i => (d i : ℂ))).charpoly.roots, z.re ≤ L) →
      A.trace.re + ∑ i, d i ≤ n * L) ∧
    (∀ s M : ℝ, ∃ (d : Fin 2 → ℝ) (r : ℝ),
      (∑ i, d i) = s ∧ M < r ∧
      IsGreatest {t : ℝ | (base + diagonal d).charpoly.IsRoot t} r) := by sorry

end OMA.S_mo_164575
