import Mathlib

/-!
Source: https://mathoverflow.net/questions/159643.
The requested uniform bound may depend on the numbers of terms and primes
and on the entire exponent array. Valuations are those of the absolute value
of a nonzero signed sum. Each listed prime is required to occur in some term.
-/

namespace OMA.S_mo_159643

theorem main : ∃ B : (k m : ℕ) → (Fin k → Fin m → ℕ) → ℕ,
    ∀ (k m : ℕ) (a : Fin k → Fin m → ℕ) (p : Fin m → ℕ),
    (∀ j, (p j).Prime) → Function.Injective p → (∀ j, ∃ i, 0 < a i j) →
    ∀ e : Fin k → ℤ, (∀ i, e i = 1 ∨ e i = -1) →
    let z : ℤ := ∑ i, e i * ∏ j, (p j : ℤ) ^ (a i j)
    z ≠ 0 → ∀ j, padicValNat (p j) z.natAbs ≤ B k m a := by sorry

end OMA.S_mo_159643
