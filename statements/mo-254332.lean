import Mathlib

/-!
# Asymptotics of the largest real root

Source: https://mathoverflow.net/questions/254332

Every positive sequence can occur as the largest root sequence under
the displayed recurrence. Thus an asymptotic needs information about
the recurrence beyond its stated form. The constant coefficient is
kept at one, with the recurrence written at positive coefficient indices.
-/

open Polynomial

namespace OMA.S_mo_254332

theorem main :
    ∀ L : ℕ → ℝ, (∀ n, 0 < L n) →
      ∃ (P : ℕ → Polynomial ℝ) (a g : ℕ → ℕ → ℝ) (f : ℕ → ℝ),
        (∀ n, (P n).natDegree = n ∧ a n 0 = 1) ∧
        (∀ n k, (P n).coeff k = (-1 : ℝ) ^ k * a n k) ∧
        (∀ n k, a (n + 1) (k + 1) =
          f (k + 1) * a n (k + 1) + g (n + 1) (k + 1) * a n k) ∧
        (∀ n, ∃ r : Fin (n + 1) → ℝ,
          Function.Injective r ∧ (∀ i, 0 < r i) ∧
          (∀ z : ℂ, ((P (n + 1)).map Complex.ofRealHom).IsRoot z ↔
            ∃ i, z = (r i : ℂ)) ∧ r 0 = L (n + 1) ∧ ∀ i, r i ≤ r 0) := by sorry

end OMA.S_mo_254332
