import Mathlib

/-!
# OEIS A227578: monotone lattice paths from (n,...,n) to (0,...,0)

Source: https://oeis.org/A227578
Credit: Sudharsan Rajendiran

A(n,k) is the number of lattice paths from {n}^k to {0}^k using steps that decrement one component
(by any positive amount) such that every point (p_1, ..., p_k) on the path satisfies
p_1 <= p_2 <= ... <= p_k. Vaclav Kotesovec conjectured (Jul 2013) that column k is asymptotic to
c(k) * (k+1)^(k*n) / n^((k^2-1)/2), where c(k) is a constant depending only on k.

Conventions: a point is `p : Fin k → ℕ`; one step replaces `p i` by some `j < p i`, and the new point
must again be weakly increasing. The count uses fuel `k * n`, enough since each step lowers the
coordinate sum by at least 1. We state the conjecture for `k ≥ 1`: column 0 is constantly 1, for
which the formula (growth n^(1/2)) is trivially false. Since all terms are positive, a constant
c(k) giving the asymptotic is necessarily positive; we require `0 < c`.
-/

namespace OMA.S_oeis_a227578

/-- Number of admissible paths from the point `p` to the origin, with `f` steps of fuel. -/
def pathsAux (k : ℕ) : ℕ → (Fin k → ℕ) → ℕ
  | 0, p => if ∀ i, p i = 0 then 1 else 0
  | f + 1, p =>
    if ∀ i, p i = 0 then 1 else
      ∑ i : Fin k, ∑ j ∈ Finset.range (p i),
        if ∀ a b : Fin k, a ≤ b → Function.update p i j a ≤ Function.update p i j b then
          pathsAux k f (Function.update p i j)
        else 0

/-- A(n,k): the number of monotone lattice paths from `{n}^k` to `{0}^k`. -/
def A (n k : ℕ) : ℕ := pathsAux k (k * n) (fun _ => n)

theorem main : ∀ k : ℕ, 1 ≤ k → ∃ c : ℝ, 0 < c ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (A n k : ℝ))
      (fun n : ℕ => c * ((k : ℝ) + 1) ^ (k * n) / (n : ℝ) ^ (((k : ℝ) ^ 2 - 1) / 2)) := by
  sorry

end OMA.S_oeis_a227578
