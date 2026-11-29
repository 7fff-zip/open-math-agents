import Mathlib

/-!
# OEIS A194659: a(n) = A104272(n) - A194658(n)

Source: https://oeis.org/A194659
Credit: Sudharsan Rajendiran

A104272(n) is the `n`-th Ramanujan prime `R_n`: the smallest number such that
`π(x) - π(x/2) ≥ n` for all `x ≥ R_n`. A194658(n) is the maximal prime `p` such that for all primes
`x ≤ p` the number of primes in the open interval `(x/2, x)` is less than `n`. A194659(n) is their
difference (offset 1). The entry states two conjectures, both stated here as a conjunction:

1. the sequence is unbounded;
2. the asymptotic density of the nonzero terms is `2/(e^2 + 1)`.

Conventions: `π` is `Nat.primeCounting`; for `R_n` it suffices to take `x` natural, with
`π(x/2) = π(⌊x/2⌋)` (`ℕ` division). The primes in `(x/2, x)` for natural `x` are the primes `m`
with `x/2 < m < x` in `ℕ` (`Finset.Ioo (x / 2) x`). The difference is taken in `ℤ`. Density of the
nonzero terms: `#{1 ≤ n ≤ N : a(n) ≠ 0} / N → 2/(e^2 + 1)` as `N → ∞`.
-/

namespace OMA.S_oeis_a194659

/-- A104272(n): the `n`-th Ramanujan prime. -/
noncomputable def R (n : ℕ) : ℕ :=
  sInf {r : ℕ | ∀ x : ℕ, r ≤ x → n ≤ Nat.primeCounting x - Nat.primeCounting (x / 2)}

/-- A194658(n): the maximal prime `p` such that every prime `x ≤ p` has fewer than `n` primes in
`(x/2, x)`. -/
noncomputable def G (n : ℕ) : ℕ :=
  sSup {p : ℕ | p.Prime ∧ ∀ x : ℕ, x ≤ p → x.Prime →
    ((Finset.Ioo (x / 2) x).filter Nat.Prime).card < n}

/-- A194659(n) = A104272(n) - A194658(n). -/
noncomputable def a (n : ℕ) : ℤ := (R n : ℤ) - (G n : ℤ)

theorem main :
    (∀ M : ℤ, ∃ n : ℕ, 1 ≤ n ∧ M < a n) ∧
      Filter.Tendsto
        (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => a n ≠ 0)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds (2 / (Real.exp 2 + 1))) := by
  sorry

end OMA.S_oeis_a194659
