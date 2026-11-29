import Mathlib

/-!
# Algebraic degree of the root of a logarithmic cosine integral

Source: https://mathoverflow.net/questions/514686

Credit: @max-otc

Conjecture: for odd n > 1, if α is real with ∫_0^π log(α + cos^n x) dx = 0, then [ℚ(α) : ℚ] = C(n-1, (n-1)/2).
Convention: for the logarithm to be a genuine logarithm, α + cos^n x > 0 on [0, π] is assumed (equivalent to α > 1 for odd n).
The degree is `Module.finrank ℚ (IntermediateField.adjoin ℚ {α})`.
Not stated here: the heuristic series computations in the post.
-/

namespace OMA.S_mo_514686

theorem main : ∀ n : ℕ, Odd n → 1 < n → ∀ α : ℝ,
    (∀ x ∈ Set.Icc 0 Real.pi, 0 < α + Real.cos x ^ n) →
    intervalIntegral (fun x => Real.log (α + Real.cos x ^ n)) 0 Real.pi MeasureTheory.volume = 0 →
    Module.finrank ℚ (IntermediateField.adjoin ℚ {α}) = Nat.choose (n - 1) ((n - 1) / 2) := by
  sorry

end OMA.S_mo_514686
