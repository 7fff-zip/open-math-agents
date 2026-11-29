import Mathlib

/-!
# natural radical and an algebraic expression in $\pi$ and/or $e$

Source: https://mathoverflow.net/questions/229702 (Włodzimierz Holsztyński, 30 January 2016).
Credit: @Aryan-Poonacha

The question takes `ℕ = {1, 2, ...}`, the radical `rad(n) = ∏ {p prime : p ∣ n}` and
`ρ = ∑_{n ∈ ℕ} 1 / (n · rad(n))`, and asks for a closed expression for `ρ`, possibly in terms
of `π` and/or `e`. The source page gives the answer: Lucia's comment `ζ(2) ζ(3) / ζ(6)`, which
the asker added to the question as a theorem with a proof. As the problem asks for a value and
the source gives one, that value is stated here: the series converges and its sum is
`ζ(2) ζ(3) / ζ(6)`.

* `rad` is Mathlib's `UniqueFactorizationMonoid.radical`; on `ℕ` it is the product of the
  prime divisors (`Nat.radical_eq_prod_primeFactors`), exactly the source's definition.
* The sum runs over `n : ℕ+`, the source's `ℕ = {1, 2, ...}`. It is a series of positive reals,
  taken in `ℂ` because Mathlib's `riemannZeta` is complex-valued.

Not stated here: Questions A, B and C about `ρ(s) = ∑ 1 / (n · rad(n)^s)`, which ask
open-endedly for as many compact expressions, other formulas, or a description of the
analytic continuation as possible; they fix no single claim.
-/

namespace OMA.S_mo_229702

/-- `ρ = ∑_{n ≥ 1} 1 / (n · rad(n))` converges, with sum `ζ(2) ζ(3) / ζ(6)`. -/
theorem main :
    HasSum (fun n : ℕ+ => 1 / ((n : ℂ) * ((UniqueFactorizationMonoid.radical (n : ℕ) : ℕ) : ℂ)))
      (riemannZeta 2 * riemannZeta 3 / riemannZeta 6) := by
  sorry

end OMA.S_mo_229702
