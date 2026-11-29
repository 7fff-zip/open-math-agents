import Mathlib

/-!
# Large subsets of the hypercube with no right angle

Source: https://mathoverflow.net/questions/186923
Credit: @petepp2

Let `𝒞 ⊆ {0,1}ⁿ` be such that `⟨x - z, y - z⟩ ≠ 0` for all `x, y, z ∈ 𝒞` with `x ≠ z`, `y ≠ z`
(Euclidean inner product), i.e. `𝒞` contains no right angle. The poser can prove
`|𝒞| ≤ c · 2^{n/2}` for a constant `1 < c < 2` and asks whether one can construct such `𝒞` with
`|𝒞| ≥ 2^{n/2}` for arbitrary `n`.

We state the positive answer for every `n ≥ 1`. Binary vectors are encoded as integer vectors with
entries in `{0, 1}`.
-/

namespace OMA.S_mo_186923

/-- MathOverflow 186923: for every `n ≥ 1` there is a right-angle-free `𝒞 ⊆ {0,1}ⁿ` with
`|𝒞| ≥ 2^{n/2}`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ C : Finset (Fin n → ℤ),
    (∀ x ∈ C, ∀ i, x i = 0 ∨ x i = 1) ∧
    (2 : ℝ) ^ ((n : ℝ) / 2) ≤ C.card ∧
    ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ z → y ≠ z →
      ∑ i, (x i - z i) * (y i - z i) ≠ 0 := by
  sorry

end OMA.S_mo_186923
