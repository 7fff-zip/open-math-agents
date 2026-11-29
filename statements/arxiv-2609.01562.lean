import Mathlib

/-!
# Points of maximal traffic on a grid with an obstruction on the antidiagonal

Source: arXiv:2609.01562
Credit: @jarrettbranch

Consider the lattice paths from `(0,0)` to `(n,n)` with unit north and east steps, and a point `B`
to be avoided; one asks at which grid point `A`, different from the endpoints, the largest number of
`B`-avoiding paths pass. *When the obstruction B lies on the antidiagonal x + y = n, the points of
maximal traffic migrate from the near-corner points (1,1) and (n-1,n-1) to boundary points ... The
migration occurs for every 8 ≤ n ≤ 375, and intermittently up to n = 495. We conjecture that the
anomaly disappears for n ≥ 496.*

Conventions:
* `paths P Q = C(Δx + Δy, Δx)` if `Q ≥ P` coordinatewise, else `0`. The number of `B`-avoiding paths
  through `A` is `N(A) = paths(O,A)·paths(A,E) - paths(O,A)·paths(A,B)·paths(B,E)
  - paths(O,B)·paths(B,A)·paths(A,E)` (for `A ≠ B`, at most one of the last two terms is non-zero;
  `N(B) = 0`), computed in `ℤ`.
* `B = (b, n - b)` with `0 < b < n`. "The anomaly disappears" is stated as: every maximizer of `N`
  over the grid points other than `(0,0), (n,n)` is `(1,1)` or `(n-1,n-1)`.
-/

namespace OMA.S_arxiv_2609_01562

/-- The number of monotone lattice paths from `P` to `Q`. -/
def paths (P Q : ℕ × ℕ) : ℤ :=
  if P.1 ≤ Q.1 ∧ P.2 ≤ Q.2 then ((Q.1 - P.1 + (Q.2 - P.2)).choose (Q.1 - P.1) : ℕ) else 0

/-- The number of `B`-avoiding paths from `(0,0)` to `(n,n)` through `A`. -/
def N (n : ℕ) (B A : ℕ × ℕ) : ℤ :=
  paths (0, 0) A * paths A (n, n) - paths (0, 0) A * paths A B * paths B (n, n)
    - paths (0, 0) B * paths B A * paths A (n, n)

/-- A grid point other than the two endpoints. -/
def Inner (n : ℕ) (A : ℕ × ℕ) : Prop := A.1 ≤ n ∧ A.2 ≤ n ∧ A ≠ (0, 0) ∧ A ≠ (n, n)

/-- The conjecture of arXiv:2609.01562. -/
theorem main : ∀ n b : ℕ, 496 ≤ n → 0 < b → b < n → ∀ A : ℕ × ℕ, Inner n A →
    (∀ A' : ℕ × ℕ, Inner n A' → N n (b, n - b) A' ≤ N n (b, n - b) A) →
    A = (1, 1) ∨ A = (n - 1, n - 1) := by
  sorry

end OMA.S_arxiv_2609_01562
