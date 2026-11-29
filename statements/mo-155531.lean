import Mathlib

/-!
# Homomesy of alignments in perfect matchings

Source: https://mathoverflow.net/questions/155531
Credit: Sudharsan Rajendiran

Let `n ≥ 2` and let `M_n` be the set of perfect matchings of `[2n] = {1, ..., 2n}`. For pairs
`p = {a, b}`, `q = {c, d}` of a matching `M` with `a < b`, `c < d`, `a < c`, the pairs are aligned
if `a < b < c < d`; `al(M)` is the number of aligned (unordered) pairs of pairs of `M`. The question
asks whether `M_n` can be partitioned into blocks of size `3` such that in every block `O` the sum
`∑_{M ∈ O} al(M)` equals `binom(n, 2)`.

Conventions: the ground set is `Fin (2 * n)`; a perfect matching is a fixed-point-free involution
`σ` of `Fin (2 * n)` (the pairs are `{i, σ i}`). An aligned pair of pairs `{a, b}`, `{c, d}` with
`a < b < c < d` is counted once through its smaller left endpoints as the pair `(a, c)` with
`a < σ a < c < σ c`. A partition of `M_n` into blocks is a `Finpartition` of `Finset.univ`.
-/

namespace OMA.S_mo_155531

/-- Perfect matchings of `Fin (2 * n)`, as fixed-point-free involutions. -/
abbrev Matching (n : ℕ) : Type :=
  {σ : Equiv.Perm (Fin (2 * n)) // ∀ i, σ (σ i) = i ∧ σ i ≠ i}

/-- `al(M)`: the number of aligned pairs of pairs `{a, σ a}`, `{c, σ c}` with
`a < σ a < c < σ c`. -/
def al {n : ℕ} (M : Matching n) : ℕ :=
  ((Finset.univ : Finset (Fin (2 * n) × Fin (2 * n))).filter
    fun p => p.1 < M.1 p.1 ∧ M.1 p.1 < p.2 ∧ p.2 < M.1 p.2).card

theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ P : Finpartition (Finset.univ : Finset (Matching n)),
      ∀ O ∈ P.parts, O.card = 3 ∧ ∑ M ∈ O, al M = n.choose 2 := by
  sorry

end OMA.S_mo_155531
