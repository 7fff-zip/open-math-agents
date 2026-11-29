import Mathlib

/-!
# Joined cubic Bézier curves as one Bézier curve of degree `3n`

Source: https://mathoverflow.net/questions/95362

Question (MathOverflow 95362). Can you represent `n` cubic Bézier curves that have been
continuously joined together by a single Bézier curve of degree `3n`? (The asker's instinct is to
take the `3n + 1` control points and use them for a degree-`3n` curve.)

`main` states the claim that this is always possible: for every chain of `n ≥ 1` cubic Bézier
curves in the plane, joined end to end, some Bézier curve of degree `3n` traces exactly the same
set of points.

Translation choices:
* Points are in `ℝ × ℝ`. The Bézier curve of degree `m` with control points `Q 0, …, Q m` is
  `t ↦ ∑ₖ C(m,k) tᵏ (1-t)^(m-k) • Q k` on `t ∈ [0, 1]`.
* The chain is given by `3n + 1` control points `P 0, …, P (3n)`; the `i`-th cubic piece has
  control points `P (3i), …, P (3i + 3)`, so consecutive pieces share an endpoint (continuously
  joined).
* "Represent" is read in the weakest way: equality of the traced point sets. The control points
  of the degree-`3n` curve are arbitrary (not necessarily the `P k`).
-/

namespace OMA.S_mo_95362

/-- The Bézier curve of degree `m` with control points `Q`. -/
noncomputable def bezier (m : ℕ) (Q : Fin (m + 1) → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ∑ k : Fin (m + 1), ((m.choose k : ℝ) * t ^ (k : ℕ) * (1 - t) ^ (m - k)) • Q k

/-- The claim: `n` joined cubic Bézier curves are always traced by one Bézier curve of
degree `3n`. -/
theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ P : Fin (3 * n + 1) → ℝ × ℝ,
    ∃ Q : Fin (3 * n + 1) → ℝ × ℝ,
      bezier (3 * n) Q '' Set.Icc 0 1 =
        ⋃ i : Fin n, bezier 3 (fun k : Fin 4 => P ⟨3 * i + k, by omega⟩) '' Set.Icc 0 1 := by
  sorry

end OMA.S_mo_95362
