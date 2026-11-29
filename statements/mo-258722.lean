import Mathlib

/-!
# Lemmas involving two partitions of integers

Source: https://mathoverflow.net/questions/258722
Credit: @ivillar

Status: known result. The asker (S. P. Glasby, Jan 2017) states the lemmas, says their proofs
are not hard, and asks for a reference. This entry states Lemma 1 of the question.

Lemma 1. If `λ ⊢ r` and `μ ⊢ s`, then
`Σ_{i ≥ 1} Σ_{j ≥ 1} min(λ_i, μ_j) = Σ_{i ≥ 1} λ'_i μ'_i`,
where `λ'` is the dual (conjugate) partition, obtained by interchanging the rows and columns
of the Young diagram of `λ`.

Formalization notes:
* A partition of `r` is a `Nat.Partition r`. Its parts form a multiset of positive integers;
  the zero parts `λ_i = 0` of the question are omitted, which changes nothing since
  `min(0, μ_j) = 0`.
* The dual partition has `λ'_i = #{j : λ_j ≥ i}` (`dual λ i`). It vanishes for `i > r`, so the
  right-hand sum over `i ≥ 1` is the finite sum over `1 ≤ i ≤ r`.
* Lemma 2 of the question (on commuting block-diagonal Jordan matrices) is not part of this
  statement.
-/

namespace OMA.S_mo_258722

/-- The `i`-th part `λ'_i` of the dual partition: the number of parts of `λ` that are `≥ i`. -/
def dual {r : ℕ} (l : Nat.Partition r) (i : ℕ) : ℕ :=
  (l.parts.filter (fun a => i ≤ a)).card

/-- Lemma 1 of the question. -/
theorem main : ∀ (r s : ℕ) (l : Nat.Partition r) (m : Nat.Partition s),
    (l.parts.map (fun a => (m.parts.map (fun b => min a b)).sum)).sum =
      ∑ i ∈ Finset.Icc 1 r, dual l i * dual m i := by
  sorry

end OMA.S_mo_258722
