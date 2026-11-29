import Mathlib

/-!
# OEIS A274163 conjecture: limit of integer counts in the trees T(k*i) is Fibonacci

Source: https://oeis.org/A274163

Credit: @max-otc

Claim: Let s(k,n) be the number of real integers (Gaussian integers with zero imaginary part) in the n-th generation of the tree T(k*i). Then for every n ≥ 1, s(k,n) converges as k → ∞ to the Fibonacci number F(n).
Conventions: generations are sets of values in the Gaussian integers; g(0) = {0}, g(1) = {1}, and g(n+2) = {p+1} ∪ {x*p} over p in g(n+1), with x = k*i. The root 0 contributes only 1, as in the comment. Convergence in ℕ is for the discrete topology.
Not stated here: the vague phrase 'limiting sequence' beyond convergence to Fibonacci.
-/

namespace OMA.S_oeis_a274163

/-- The n-th generation of the tree with root 0 where x is substituted by `x`
(values in the Gaussian integers). -/
def gen (x : GaussianInt) : ℕ → Finset GaussianInt
  | 0 => {0}
  | 1 => {1}
  | (n + 2) => (gen x (n + 1)).image (fun p => p + 1) ∪ (gen x (n + 1)).image (fun p => x * p)

/-- s(k,n): number of real integers (imaginary part zero) in generation n of T(k*i). -/
def s (k n : ℕ) : ℕ :=
  ((gen ⟨0, (k : ℤ)⟩ n).filter (fun p => p.im = 0)).card

/-- For each n ≥ 1, s(k,n) tends to Fibonacci n as k grows. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    Filter.Tendsto (fun k : ℕ => s k n) Filter.atTop (nhds (Nat.fib n)) := by
  sorry

end OMA.S_oeis_a274163
