import Mathlib

/-!
# A hook-content identity for partitions (Macdonald I.5)

Source: https://mathoverflow.net/questions/373136

Status: known result (stated in I. G. Macdonald, *Symmetric Functions and Hall Polynomials*,
cited by the asker as I.5; MathOverflow question by ArB, 2020-10-02). The asker states the identity
`Σ_{x ∈ λ} (h(x)^2 - c(x)^2) = |λ|^2`, notes that it follows by induction on `|λ|`, and asks for a
direct combinatorial proof. This entry states the identity.

Conventions:
* A partition is given by its row lengths `l 0 ≥ l 1 ≥ ⋯ ≥ l (r - 1)`, as an antitone function
  `l : ℕ → ℕ` with `l i = 0` for `i ≥ r` (zero rows are allowed and contain no cells).
* Cells are `(i, j)` with `i < r`, `j < l i` (0-indexed, row `i`, column `j`).
* `conj l r j = #{i < r : j < l i}` is the length of column `j` (the conjugate partition).
* The hook length of `(i, j)` is `h = (l i - j - 1) + (conj l r j - i - 1) + 1` (arm + leg + 1)
  and its content is `c = j - i`; both are computed in `ℤ`.
* `|λ| = Σ_{i < r} l i`.
-/

namespace OMA.S_mo_373136

/-- The length of column `j`: the number of rows `i < r` with `j < l i`. -/
def conj (l : ℕ → ℕ) (r j : ℕ) : ℕ := ((Finset.range r).filter (fun i => j < l i)).card

/-- The hook length of the cell `(i, j)`. -/
def hook (l : ℕ → ℕ) (r i j : ℕ) : ℤ := (l i : ℤ) - j + conj l r j - i - 1

/-- The content `j - i` of the cell `(i, j)`. -/
def content (i j : ℕ) : ℤ := (j : ℤ) - i

/-- Macdonald's identity `Σ_{x ∈ λ} (h(x)^2 - c(x)^2) = |λ|^2`. -/
theorem main : ∀ (r : ℕ) (l : ℕ → ℕ), Antitone l → (∀ i, r ≤ i → l i = 0) →
    ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range (l i), (hook l r i j ^ 2 - content i j ^ 2) =
      (∑ i ∈ Finset.range r, (l i : ℤ)) ^ 2 := by
  sorry

end OMA.S_mo_373136
