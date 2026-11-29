import Mathlib

/-!
# Countably generated subfields of ℂ embed into a finite extension of ℚ_p

Source: https://mathoverflow.net/questions/294691

Credit: @max-otc

Claim: every countably generated (equivalently, countable) subfield K of ℂ admits a field embedding into some finite field extension of ℚ_p, for some prime p. The asker states no expected answer, so the claim is stated as asked, in the positive direction.
Convention: 'countably generated' is formalized as `Countable K`. The finite extension L is quantified inside the claim, and the embedding is a ring homomorphism, which is automatically injective since K is a field. The ℚ_p-only variant is not stated separately, because the question allows finite extensions.
-/

namespace OMA.S_mo_294691

theorem main : ∀ K : Subfield ℂ, Countable K →
    ∃ (p : ℕ) (_ : Fact p.Prime) (L : Type) (_ : Field L) (_ : Algebra ℚ_[p] L),
      FiniteDimensional ℚ_[p] L ∧ Nonempty (K →+* L) := by
  sorry

end OMA.S_mo_294691
