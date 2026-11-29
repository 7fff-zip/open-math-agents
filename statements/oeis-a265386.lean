import Mathlib

/-!
# OEIS A265386: Fibonacci-like recurrence through the Gray code, a(n) = gray(gray(a(n-1)) + gray(a(n-2)))

Source: https://oeis.org/A265386
Credit: Sudharsan Rajendiran

A265386: the sequence defined by `a(1) = a(2) = 1` and `a(n) = gray(gray(a(n-1)) + gray(a(n-2)))` for `n ≥ 3`, where
`gray(m) = A003188(m) = m XOR floor(m/2)` is the binary-reflected Gray code. Stanislav Sykora conjectured
(Dec 2015) that the mean growth rate `r(n) = (a(2n)/a(n))^(1/n)` converges to sqrt(2). We state this
convergence; the accompanying remark about fluctuations of `a(n)/a(n-1)` is informal and not stated.

Conventions: offset 1; the value `a 0 = 0` is a placeholder that does not affect the limit.
-/

namespace OMA.S_oeis_a265386

/-- The binary-reflected Gray code `gray(m) = m XOR floor(m/2)` (A003188). -/
def gray (m : ℕ) : ℕ := Nat.xor m (m / 2)

/-- A265386(n), with placeholder `a 0 = 0`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | n + 3 => gray (gray (a (n + 2)) + gray (a (n + 1)))

theorem main :
    Filter.Tendsto (fun n : ℕ => ((a (2 * n) : ℝ) / a n) ^ ((1 : ℝ) / n)) Filter.atTop
      (nhds (Real.sqrt 2)) := by
  sorry

end OMA.S_oeis_a265386
