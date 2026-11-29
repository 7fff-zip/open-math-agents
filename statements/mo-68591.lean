import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# A uniform cutoff for distinguishing permutations by their ℓᵖ norms

Source: https://mathoverflow.net/questions/68591
Credit: @marcusbuffett

The last question asks for a cutoff independent of the alphabet size. Since
the norm is invariant under reordering, a sequence is represented by its
multiset. The symbol represented by `i : Fin n` is `i.val + 1`. For
positive exponents we compare the sums of powers.
-/

namespace OMA.S_mo_68591

noncomputable def powerSum {n : ℕ} (p : ℝ) (s : Multiset (Fin n)) : ℝ :=
  (s.map fun i => ((i.val + 1 : ℕ) : ℝ) ^ p).sum

theorem main :
    ∃ cutoff : ℝ, ∀ (n : ℕ) (_ : 0 < n) (p : ℝ), 0 < p → cutoff < p →
      ∀ s : Multiset (Fin n), s.card = n →
        powerSum p s = powerSum p (Finset.univ : Finset (Fin n)).val →
          s = (Finset.univ : Finset (Fin n)).val := by
  sorry

end OMA.S_mo_68591
