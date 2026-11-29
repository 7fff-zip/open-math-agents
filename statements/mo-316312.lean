import Mathlib

namespace OMA.S_mo_316312

theorem main :
    ∀ (n : ℕ) (α w : ℝ), 1 < w → 0 < α → α < 1 →
    let t := min 1 (α / (w * (1 - α)))
    (∑ i ∈ (Finset.range (n + 1)).filter (fun (i : ℕ) => (i : ℝ) ≤ α * n),
      (n.choose i : ℝ) * w ^ i) ≤ (1 + w * t) ^ n / t ^ (α * n) := by
  sorry

end OMA.S_mo_316312
