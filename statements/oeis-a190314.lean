import Mathlib

/-!
# OEIS A190314: Number of cycles in all endofunctions on {1,...,n}

Source: https://oeis.org/A190314
Credit: Sudharsan Rajendiran

A190314(n) is the total number of cycles (self loops included) in the functional digraphs of all
`n^n` endofunctions of an `n`-element set. Velin Yanev conjectured (Apr 14 2024) that
`a(n) = n^n * Integral_{t=0..oo} ((t + 1)^n - 1)/(t e^(n t)) dt` for `n > 0`; we state this identity
(as a Lebesgue integral over `(0, ∞)`). His second conjectured formula, involving hypergeometric,
upper incomplete gamma (at negative parameters) and polygamma functions with a complex term `i π`,
is not stated here, since these special functions are not available in Mathlib.

Conventions: endofunctions are `f : Fin n → Fin n`; the cycles of `f` are counted as the distinct
forward orbits `{f^[k] x | k : ℕ}` of the periodic points `x` (those with `f^[k] x = x` for some
`k > 0`).
-/

namespace OMA.S_oeis_a190314

/-- The number of cycles of the functional digraph of `f`. -/
noncomputable def cycles {n : ℕ} (f : Fin n → Fin n) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun x => ∃ k : ℕ, 0 < k ∧ f^[k] x = x)).image
    (fun x => Finset.univ.filter (fun y => ∃ k : ℕ, f^[k] x = y))).card

/-- A190314(n): the total number of cycles over all endofunctions of `Fin n`. -/
noncomputable def a (n : ℕ) : ℕ := ∑ f : Fin n → Fin n, cycles f

theorem main :
    ∀ n : ℕ, 0 < n →
      (a n : ℝ) = (n : ℝ) ^ n *
        ∫ t in Set.Ioi (0 : ℝ), ((t + 1) ^ n - 1) / (t * Real.exp ((n : ℝ) * t)) := by
  sorry

end OMA.S_oeis_a190314
