import Mathlib

/-!
# Artinian local rings as quotients of truncated polynomial rings over a field

Source: https://mathoverflow.net/questions/144545

Question (MathOverflow 144545). Let `R` be a Noetherian commutative ring whose spectrum is a single
point, that is, an Artinian local ring. Choosing generators `u_1, …, u_n` of its maximal ideal
with `u_i ^ a_i = 0`, the asker tries to build a surjection
`k[x_1, …, x_n] / (x_1 ^ a_1, …, x_n ^ a_n) → R`, `x_i ↦ u_i`, for a field `k`. Is every Artinian
local ring such a quotient of a nilpotent (truncated polynomial) algebra over a field?

`main` states the answer: no. It is not true that every Artinian local ring `R` admits, for some
field `k`, some `n` and some exponents `a`, a surjective ring homomorphism
`k[x_1, …, x_n] / (x_1 ^ a_1, …, x_n ^ a_n) → R`.

The follow-up variant with residue field of characteristic zero is not formalized here.
-/

namespace OMA.S_mo_144545

/-- Not every Artinian local ring is a quotient of a truncated polynomial ring over a field. -/
theorem main :
    ¬ ∀ (R : Type) [CommRing R] [IsArtinianRing R] [IsLocalRing R],
      ∃ (k : Type) (_ : Field k) (n : ℕ) (a : Fin n → ℕ)
        (φ : (MvPolynomial (Fin n) k ⧸
          Ideal.span (Set.range fun i => (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ a i)) →+* R),
        Function.Surjective φ := by
  sorry

end OMA.S_mo_144545
