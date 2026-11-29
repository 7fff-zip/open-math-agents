import Mathlib

/-!
For Matt Diamond's two-dimensional sine map, the squared distance to the
origin admits a geometric bound. Above the contraction threshold there is
an orbit of least period eight alternating between the axes and diagonals.
Source: https://mathoverflow.net/q/313194
-/

namespace OMA.S_mo_313194

open scoped Topology

noncomputable def step (k : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sin (k*(p.2+p.1)), Real.sin (k*(p.2-p.1)))

def energy (p : ℝ × ℝ) : ℝ := p.1^2+p.2^2

theorem main : ∀ k : ℝ, (∀ n (p : ℝ × ℝ),
    energy ((step k)^[n] p) ≤ (2*k^2)^n * energy p) ∧
    (1 < 2*k^2 → ∃ x : ℝ, 0 < x ∧ x ≤ 1 ∧ Function.minimalPeriod (step k) (x,0) = 8) := by sorry

end OMA.S_mo_313194
