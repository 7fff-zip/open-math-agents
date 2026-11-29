import Mathlib

/-!
# Heights of contracted ideals

Source: https://mathoverflow.net/questions/309858
Credit: @koolkao

## The problem (as the source states it)

Let $R$ be a non-noetherian domain. $S$ be a multiplicatively closed subset of $R$. Let
$S^{-1}R$ be a localisation of $R$, where all element of $S$ is invertible. Suppose we have an
ideal $I$ of $R$. Let us denote by $I^{\mathrm{e}}$ the extended ideal $IS^{-1}R$ in the ring
$S^{-1}R$. Then I would like to ask

Q. Does the following inequality holds? ${\mathrm{ht}}(I) \geq {\mathrm{ht}}(I^{\mathrm{e}})$,
where ${\mathrm{ht}}(I)$ is considered in the ring $R$, and ${\mathrm{ht}}(I^{\mathrm{e}})$ in
$S^{-1}R$.

## Formalization notes

* The answer is no, so `main` states the negation of the universal claim: it is not true that for
  every non-noetherian integral domain `R`, every multiplicative set `S` and every ideal `I`,
  `ht(I^e) ≤ ht(I)`.
* `R` ranges over commutative rings in `Type` with `IsDomain R` and `¬ IsNoetherianRing R`.
* A multiplicatively closed subset is a `Submonoid R`; the localisation `S⁻¹R` is Mathlib's
  `Localization S`, and `I^e` is `Ideal.map (algebraMap R (Localization S)) I`.
* Heights are Mathlib's `Ideal.height` (values in `ℕ∞`): the infimum of the heights of the minimal
  primes over the ideal, so the unit ideal has height `⊤`. The source puts no further conditions
  on `S` or `I` (it does not require `I` proper or `S ∩ I = ∅`), and neither does the statement;
  the counterexample (MvPolynomial over `ℚ` in countably many variables, `S` the powers of `x₁`,
  `I = (x₁x₂, x₁x₃)`) has `I` proper, `0 ∉ S`, `S ∩ I = ∅` and `I^e` proper, so it does not depend
  on the convention for the unit ideal.
-/

namespace OMA.S_mo_309858

/-- The answer is no: some non-noetherian domain has an ideal `I` with `ht(I) < ht(I^e)`. -/
theorem main : ¬ ∀ (R : Type) [CommRing R] [IsDomain R], ¬ IsNoetherianRing R →
    ∀ (S : Submonoid R) (I : Ideal R),
      (Ideal.map (algebraMap R (Localization S)) I).height ≤ I.height := by
  sorry

end OMA.S_mo_309858
