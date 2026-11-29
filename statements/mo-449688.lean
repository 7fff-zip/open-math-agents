import Mathlib

/-!
# MathOverflow 449688: partitions with ordered blocks, weights, and unimodular roots

Source: https://mathoverflow.net/questions/449688
Credit: Sudharsan Rajendiran

Consider the partitions of `[n] = {1, ..., n}` into exactly `m` blocks, each block internally
ordered (the order of the blocks themselves does not matter). For a block `P` let `w(P)` be the
number of elements of `P` smaller than the first element of `P`, and let `w(π) = ∑_{P ∈ π} w(P)`.
Let `W(ℓ, n, m)` be the number of such partitions of weight `ℓ`. The problem: show that for each
`n, m` the polynomial `P_{n,m}(x) = ∑_{ℓ=0}^{n-m} W(ℓ, n, m) x^ℓ` has all its complex roots on the
unit circle `|z| = 1`. For example `P_{6,2}(x) = 274 + 404x + 444x^2 + 404x^3 + 274x^4`.

Conventions: the ground set `[n]` is modelled by `Fin n` (relabelling `i ↦ i - 1` preserves the
order, hence the weights). A partition into `m` internally ordered blocks is a finset `S` of lists
of elements of `Fin n` with `m` members, each nonempty and duplicate-free, pairwise disjoint, and
covering `Fin n`. The first element of a block `a :: t` is `a`, and its weight is the number of
entries of `t` below `a`. Roots are taken in `ℂ` via `Polynomial.roots`.
-/

namespace OMA.S_mo_449688

/-- `S` is a partition of `Fin n` into `m` internally ordered blocks. -/
def IsOrderedPartition {n : ℕ} (m : ℕ) (S : Finset (List (Fin n))) : Prop :=
  S.card = m ∧ (∀ l ∈ S, l ≠ [] ∧ l.Nodup) ∧
    (∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ ≠ l₂ → ∀ i, i ∈ l₁ → i ∉ l₂) ∧ ∀ i : Fin n, ∃ l ∈ S, i ∈ l

/-- The weight of a block `l`: the number of its elements smaller than its first element. -/
def blockWeight {n : ℕ} (l : List (Fin n)) : ℕ :=
  match l with
  | [] => 0
  | a :: t => (t.filter fun i => decide (i < a)).length

/-- The weight `w(π)` of an ordered-block partition. -/
def weight {n : ℕ} (S : Finset (List (Fin n))) : ℕ := ∑ l ∈ S, blockWeight l

/-- `W(ℓ, n, m)`: the number of partitions of `[n]` into `m` internally ordered blocks of weight
`ℓ`. -/
noncomputable def W (ℓ n m : ℕ) : ℕ :=
  {S : Finset (List (Fin n)) | IsOrderedPartition m S ∧ weight S = ℓ}.ncard

/-- `P_{n,m}(x) = ∑_{ℓ=0}^{n-m} W(ℓ, n, m) x^ℓ` as a complex polynomial. -/
noncomputable def P (n m : ℕ) : Polynomial ℂ :=
  ∑ ℓ ∈ Finset.range (n - m + 1), Polynomial.C (W ℓ n m : ℂ) * Polynomial.X ^ ℓ

theorem main : ∀ n m : ℕ, ∀ z ∈ (P n m).roots, ‖z‖ = 1 := by
  sorry

end OMA.S_mo_449688
