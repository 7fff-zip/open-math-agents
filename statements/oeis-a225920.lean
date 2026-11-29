import Mathlib

/-!
# OEIS A225920: block sums of 1/(n+5) chained by increasing comparison

Source: https://oeis.org/A225920
Credit: Sudharsan Rajendiran

With `f(n) = 1/(n+5)`, A225920 is defined by `a(1) = 1` and, for `n > 1`, `a(n)` is the least `k`
such that `f(a(n-1)+1) + ... + f(k) > f(a(n-2)+1) + ... + f(a(n-1))`. Following the OEIS example and
Mathematica program, for `n = 2` the right-hand side is the value `1`, so `a(2)` is the least `k` with
`f(2) + ... + f(k) > 1` (data: `1, 13, 48, ...`). Clark Kimberling (May 2013, see A225918) conjectured
that `a(n)` is linearly recurrent. (Max Alekseyev, Jan 2022, found no linear recurrence of order
below 50.)

Conventions: `a` is indexed from `1` (`a 0 = 0` is a dummy value). Linearly recurrent means: there are
an order `d` and rational coefficients `c 0, ..., c (d-1)` with
`a(n+d) = c 0 * a(n) + ... + c (d-1) * a(n+d-1)` for all `n ≥ 1`. This is equivalent to the
recurrence holding for all sufficiently large `n` (raise the order and pad with zero coefficients).
-/

namespace OMA.S_oeis_a225920

/-- `f(n) = 1/(n+5)`. -/
def f (n : ℕ) : ℚ := 1 / ((n : ℚ) + 5)

/-- `S lo hi = f(lo+1) + ... + f(hi)`. -/
def S (lo hi : ℕ) : ℚ := ∑ i ∈ Finset.Ioc lo hi, f i

/-- A225920(n) for `n ≥ 1`; `a 0 = 0` is a dummy value. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => sInf {k | 1 < S 1 k}
  | n + 3 => sInf {k | S (a (n + 1)) (a (n + 2)) < S (a (n + 2)) k}

theorem main :
    ∃ d : ℕ, ∃ c : Fin d → ℚ, ∀ n : ℕ, 1 ≤ n →
      (a (n + d) : ℚ) = ∑ i : Fin d, c i * (a (n + (i : ℕ)) : ℚ) := by
  sorry

end OMA.S_oeis_a225920
