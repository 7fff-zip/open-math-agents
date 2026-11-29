import Mathlib

/-!
# Picking out an odd subset

Source: https://mathoverflow.net/questions/83595

For every proposed logarithmic cutoff there are arbitrarily large N and
two disjoint subsets of {1, ..., N}, at least one nonempty, whose residue
counts agree at every modulus below the cutoff. Their union is a nonempty
subset whose residue counts are all even at those moduli. This answers
both questions, including the reading with a constant in the first cutoff.
-/

namespace OMA.S_mo_83595

def residueCount {N : ℕ} (S : Finset (Fin N)) (p a : ℕ) : ℕ :=
  (S.filter (fun i => (i.val + 1) % p = a)).card

theorem main :
    ∀ C : ℝ, 0 < C → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 0 < N ∧
      ∃ A B : Finset (Fin N), Disjoint A B ∧ (A ∪ B).Nonempty ∧
        ∀ p : ℕ, 0 < p → (p : ℝ) < C * Real.log (N : ℝ) → ∀ a : ℕ,
          residueCount A p a = residueCount B p a ∧ Even (residueCount (A ∪ B) p a) := by
  sorry

end OMA.S_mo_83595
