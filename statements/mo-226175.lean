import Mathlib

namespace OMA.S_mo_226175

/--
MathOverflow 226175: Let `R` be a commutative ring with identity and `{f_i(x)}_{i ∈ I}` be a family
of polynomials in `R[x]`. If for every subset `A ⊆ ℤ` the quotient ring
`R / ⟨f_i(n)^2 - f_i(n) : i ∈ I, n ∈ A⟩` has finitely many idempotent elements,
must `R[x] / ⟨f_i(x)^2 - f_i(x) : i ∈ I⟩` also have finitely many idempotent elements?
-/
theorem main :
    ∀ (R : Type) [CommRing R] (I : Type) (f : I → Polynomial R),
      (∀ (A : Set ℤ),
        {e : R ⧸ Ideal.span {r : R | ∃ (i : I) (n : ℤ), n ∈ A ∧
            r = ((f i).eval (n : R)) ^ 2 - (f i).eval (n : R)} |
          IsIdempotentElem e}.Finite) →
      {e : Polynomial R ⧸ Ideal.span {p : Polynomial R | ∃ i : I, p = (f i) ^ 2 - f i} |
        IsIdempotentElem e}.Finite := by
  sorry

end OMA.S_mo_226175
