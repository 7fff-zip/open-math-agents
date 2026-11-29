import Mathlib

/-!
# Do perfect powers repel partition numbers?

Source: arXiv:2501.03754
Credit: @jarrettbranch

The paper conjectures: *If k > 1 and Δ_k(n) is the distance between p(n) and the nearest k-th power,
then for every d ≥ 0 ... there are at most finitely many n for which Δ_k(n) ≤ d.* (The sharper
growth conjectures on `M_k(d)` are not formalized.)

Conventions:
* `p(n)` is the number of partitions of `n`, `Fintype.card (Nat.Partition n)`. `k`-th powers are
  `m^k` with `m ∈ ℕ`; `Δ_k(n) ≤ d` means `|p(n) - m^k| ≤ d` for some `m`, computed in `ℤ`.
-/

namespace OMA.S_arxiv_2501_03754

/-- The finiteness conjecture of arXiv:2501.03754. -/
theorem main : ∀ k : ℕ, 1 < k → ∀ d : ℕ,
    {n : ℕ | ∃ m : ℕ, |(Fintype.card (Nat.Partition n) : ℤ) - (m : ℤ) ^ k| ≤ d}.Finite := by
  sorry

end OMA.S_arxiv_2501_03754
