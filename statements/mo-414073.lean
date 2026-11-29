import Mathlib

namespace OMA.S_mo_414073

/-- MathOverflow 414073, "Is the image of the exponential map of a complex semisimple group
Zariski open?" https://mathoverflow.net/questions/414073

Question: for a semisimple complex algebraic group `G`, is the image of `exp : 𝔤 → G`
Zariski open in `G`?

We state the asker's claim for the semisimple groups `G = SL(n, ℂ)`, `n ≥ 2`, with
`𝔤 = sl(n, ℂ)` the traceless matrices and `exp` the matrix exponential. "Zariski open in `G`"
means: the complement of the image inside `G` is cut out in `G` by polynomial equations in the
matrix entries, i.e. there is a set `S` of polynomials in the `n²` entries such that a matrix
`A` with `det A = 1` lies outside the image exactly when every `p ∈ S` vanishes at `A`. -/
theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ S : Set (MvPolynomial (Fin n × Fin n) ℂ),
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.det = 1 →
        ((¬ ∃ X : Matrix (Fin n) (Fin n) ℂ, X.trace = 0 ∧ NormedSpace.exp X = A) ↔
          ∀ p ∈ S, MvPolynomial.eval (fun ij : Fin n × Fin n => A ij.1 ij.2) p = 0) := by
  sorry

end OMA.S_mo_414073
