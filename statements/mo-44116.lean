import Mathlib

/-!
# A kernel-intersection operator built from two operators over a finite field

Source: https://mathoverflow.net/questions/44116

Question (MathOverflow 44116, 2010). Let `V` be a finite-dimensional vector space over a finite
field `k` and let `A`, `B` be endomorphisms of `V`. Over the complex numbers the operator
`C = A^* A + B^* B` satisfies `ker C = ker A ∩ ker B`. Is there an operator `C`, given by a
natural formula in `A` and `B` over a finite field, whose kernel is `ker A ∩ ker B`?

`main` states the negative answer for formulas that are noncommutative polynomials in `A` and
`B`: it is not true that for every finite field `k` there is a single noncommutative polynomial
`p` in two variables over `k` such that, for every `n` and all `n × n` matrices `A`, `B` over
`k`, the kernel of `p(A, B)` is the intersection of the kernels of `A` and `B`.

Conventions:
* Noncommutative polynomials in two variables are elements of `FreeAlgebra k (Fin 2)`, and
  `p(A, B)` is `FreeAlgebra.lift k ![A, B] p`.
* The kernel condition is stated vector by vector with `Matrix.mulVec`.
-/

namespace OMA.S_mo_44116

/-- It is not true that over every finite field `k` some noncommutative polynomial `p` in two
variables satisfies `ker p(A, B) = ker A ∩ ker B` for all square matrices `A`, `B` over `k`. -/
theorem main :
    ¬ ∀ (k : Type) [Field k] [Fintype k], ∃ p : FreeAlgebra k (Fin 2),
      ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) k) (v : Fin n → k),
        (FreeAlgebra.lift k ![A, B] p).mulVec v = 0 ↔ (A.mulVec v = 0 ∧ B.mulVec v = 0) := by
  sorry

end OMA.S_mo_44116
