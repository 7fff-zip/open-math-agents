import Mathlib

/-!
# MO 134137: differences of numbers of helicity states in 4-dimensional strings

Source: https://mathoverflow.net/questions/134137
Credit: Sudharsan Rajendiran

Let `h(x, q) = ∏_{i ≥ 1} 1/((1 - q^i x)(1 - q^i/x)) = ∑_N q^N ∑_n h_{N,n} x^n`. The question
(Norbert Dragon) asks whether the differences `d_{N,n} = h_{N,n} - h_{N,n+1}` are nonnegative for
all `N ≥ 2` and all `n ≥ 0`; this is confirmed numerically for `N ≤ 51`. (For `N = 1` one has
`d_{1,0} = -1`.) We state the conjectured positive answer.

Conventions: expanding the product, `h_{N,n}` is the number of pairs of integer partitions
`(λ, μ)` with `|λ| + |μ| = N` and (number of parts of `λ`) `-` (number of parts of `μ`) `= n`. We
define it as such for `n : ℕ` (only `n ≥ 0` is needed) and state `h N (n + 1) ≤ h N n`.
-/

namespace OMA.S_mo_134137

/-- `h N n`: the coefficient of `q^N x^n` in `∏_{i ≥ 1} 1/((1 - q^i x)(1 - q^i/x))`, i.e. the
number of pairs of partitions `(λ, μ)` with `|λ| + |μ| = N` and `λ` having exactly `n` more parts
than `μ`. -/
def h (N n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (N + 1),
    ((Finset.univ : Finset (Nat.Partition k × Nat.Partition (N - k))).filter
      (fun p => Multiset.card p.1.parts = Multiset.card p.2.parts + n)).card

theorem main : ∀ N : ℕ, 2 ≤ N → ∀ n : ℕ, h N (n + 1) ≤ h N n := by
  sorry

end OMA.S_mo_134137
