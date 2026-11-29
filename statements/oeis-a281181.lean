import Mathlib

/-!
# OEIS A281181: C(x) = cosh(Integral C(x)^3 dx), eventual periodicity modulo k

Source: https://oeis.org/A281181
Credit: Sudharsan Rajendiran

A281181(n) is defined through the e.g.f. `C(x) = Sum_n a(n) x^(2n)/(2n)!` satisfying
`C(x) = cosh( Integral C(x)^3 dx )` (offset 0; data 1, 1, 13, 493, 37369, ...). Peter Bala
(Feb 2026) conjectured that for every positive integer `k` the sequence `a(n)` reduced modulo `k`
is eventually periodic with period dividing `phi(k)^2`. Since the least eventual period divides
`phi(k)^2` exactly when `phi(k)^2` is itself an eventual period, we state: for every `k ≥ 1` there
is `N` with `a(n + phi(k)^2) ≡ a(n) (mod k)` for all `n ≥ N`.

Conventions: with `S(x) = sinh( Integral C(x)^3 dx )` (A281180), the defining equation is
equivalent to the system `S' = C^4`, `C' = C^3 S`, `C(0) = 1`, `S(0) = 0` (formulas (2.a), (2.b),
(4.a), (4.b) of the entry), which determines `C` and `S` uniquely as power series over `ℚ`. The
theorem takes any such `C, S` and any integer sequence `a` with `a(n) = (2n)! [x^(2n)] C(x)` as
hypotheses (the terms are integers, as in the data). `phi` is `Nat.totient`.
-/

namespace OMA.S_oeis_a281181

open PowerSeries in
theorem main :
    ∀ (C S : PowerSeries ℚ) (a : ℕ → ℤ),
      constantCoeff C = 1 → constantCoeff S = 0 →
      derivative ℚ S = C ^ 4 → derivative ℚ C = C ^ 3 * S →
      (∀ n : ℕ, (a n : ℚ) = ((2 * n).factorial : ℚ) * coeff (2 * n) C) →
      ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        a (n + Nat.totient k ^ 2) ≡ a n [ZMOD (k : ℤ)] := by
  sorry

end OMA.S_oeis_a281181
