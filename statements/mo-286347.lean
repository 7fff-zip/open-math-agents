import Mathlib

namespace OMA.S_mo_286347

/-- Is there an integral domain `R`, a size `n` and a ring homomorphism `f : R → Mₙ(R)` such
that `f r` is a non-diagonal matrix for some `r ∈ R`, and can such an `f` be chosen injective?
(Both questions together: an injective such `f` exists.) -/
theorem main :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (n : ℕ)
      (f : R →+* Matrix (Fin n) (Fin n) R),
      Function.Injective f ∧ ∃ r : R, ¬ (f r).IsDiag := by
  sorry

end OMA.S_mo_286347
