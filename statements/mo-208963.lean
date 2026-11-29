import Mathlib

/-!
# Nonexistence of a universal characteristic-zero lift

Source: https://mathoverflow.net/questions/208963

The factoring direction is the one in the question's displayed composite:
a lift T mapping to S would have to admit a map T to the proposed recipient R.
The stronger statement here uses only test rings T whose quotient by p is S.
-/

namespace OMA.S_mo_208963

theorem main :
    ∀ (p : ℕ), 0 < p → ∀ (S : Type) [CommRing S] [CharP S p]
      (R : Type) [CommRing R] [CharZero R],
      ∃ (T : Type) (hT : CommRing T),
        letI := hT
        CharZero T ∧
          (∃ q : T →+* S, Function.Surjective q ∧
            RingHom.ker q = Ideal.span ({(p : T)} : Set T)) ∧
          IsEmpty (T →+* R) := by
  sorry

end OMA.S_mo_208963

