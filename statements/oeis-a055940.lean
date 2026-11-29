import Mathlib

/-!
# OEIS A055940: Counterbalanced numbers

Source: https://oeis.org/A055940
Credit: Sudharsan Rajendiran

A055940 lists the composite numbers `k` such that `phi(k)/(sigma(k) - k)` is an integer.
Amiram Eldar (Apr 13 2020) records the results of Banks and Luca (2007): the number `N(x)` of terms
`≤ x` satisfies `N(x) ≤ x * exp(-((1/3) (log 8)^(1/3) + o(1)) (log x)^(1/3) (log log x)^(1/3))` as
`x → ∞`, and under Dickson's conjecture the sequence is infinite, since for each positive integer `m`,
if `p = 5m + 1` and `q = 20m + 13` are primes then `p q` is a term.

We state the conjunction of: the upper bound for `N(x)` (the `o(1)` term is an explicit function
`f` tending to `0`); the claim that `p q` is a term for each such `m`; and the conditional infinitude,
where the only instance of Dickson's conjecture needed is that `5m + 1` and `20m + 13` are
simultaneously prime for infinitely many `m`.

Conventions: composite means `1 < k` and `k` not prime; `sigma(k) - k` is natural subtraction
(at least `1` for `k > 1`); integrality is divisibility `sigma(k) - k ∣ phi(k)`.
-/

namespace OMA.S_oeis_a055940

/-- `k` is a counterbalanced number: composite with `sigma(k) - k` dividing `phi(k)`. -/
def IsTerm (k : ℕ) : Prop :=
  1 < k ∧ ¬ k.Prime ∧ (ArithmeticFunction.sigma 1 k - k) ∣ Nat.totient k

/-- `N(x)`: the number of terms `≤ x`. -/
noncomputable def N (x : ℝ) : ℕ :=
  open Classical in ((Finset.Icc 1 ⌊x⌋₊).filter IsTerm).card

theorem main :
    (∃ f : ℝ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ᶠ x in Filter.atTop, (N x : ℝ) ≤
        x * Real.exp (-(((1 / 3 : ℝ) * Real.log 8 ^ (1 / 3 : ℝ) + f x) *
          Real.log x ^ (1 / 3 : ℝ) * Real.log (Real.log x) ^ (1 / 3 : ℝ)))) ∧
    (∀ m : ℕ, 1 ≤ m → (5 * m + 1).Prime → (20 * m + 13).Prime →
      IsTerm ((5 * m + 1) * (20 * m + 13))) ∧
    (Set.Infinite {m : ℕ | (5 * m + 1).Prime ∧ (20 * m + 13).Prime} →
      Set.Infinite {k : ℕ | IsTerm k}) := by
  sorry

end OMA.S_oeis_a055940
