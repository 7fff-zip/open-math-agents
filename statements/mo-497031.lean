import Mathlib

/-!
# Power series and convergence of functions over complete local ring

Source: https://mathoverflow.net/questions/497031/power-series-and-convergence-of-functions-over-complete-local-ring
Credit: @xor2k

The question (MathOverflow 497031) reads:
  Let (R, 𝔪) be a complete local ring and let's assume that f : R → R be a continuous function.
  Is it true that there exists a power series g(t) ∈ R[[t]] and some N > 0 such that
  f(t_0) = g(t_0) for every t_0 ∈ 𝔪^N?
  What about if we only assume that lim_{x → 0} f(x) = 0?
  Note: Given a power series g(t) ∈ R[[t]], we can write g(t) = ∑_{n=0}^∞ a_n t^n, and so given
  some t_0 ∈ 𝔪 we have that ∑_{n=0}^N a_n t_0^n converges to some value as N → ∞, and we call
  this value g(t_0).

What is stated: the first question (Is it true that ...), for every complete local ring. The
second question (only assuming lim_{x → 0} f(x) = 0) is not stated.

Conventions and reading choices:
* A complete local ring is a commutative local ring `R` that is complete and separated for its
  𝔪-adic topology (`IsAdicComplete (maximalIdeal R) R`). Many authors also require complete
  local rings to be Noetherian; this is added as a hypothesis (`IsNoetherianRing R`), which only
  restricts the class of rings for which the claim is asserted.
* The topology on `R` (for the continuity of f and for the convergence of the series) is the
  𝔪-adic topology `(maximalIdeal R).adicTopology`; it is passed explicitly with `@` because it
  is not a global instance.
* g(t_0) = f(t_0) is read as in the note of the question: the partial sums
  ∑_{n < M} a_n t_0^n, with a_n the coefficients of g, converge to f(t_0) as M → ∞.
* The ring is taken in `Type` (universe 0).
-/

namespace OMA.S_mo_497031

open IsLocalRing

/-- The first question: for every complete (Noetherian) local ring `R` and every 𝔪-adically
continuous `f : R → R` there are a power series `g` and `N > 0` with `f(t_0) = g(t_0)` for all
`t_0 ∈ 𝔪^N`. -/
theorem main : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (f : R → R),
    @Continuous R R (maximalIdeal R).adicTopology (maximalIdeal R).adicTopology f →
    ∃ g : PowerSeries R, ∃ N : ℕ, 0 < N ∧ ∀ t₀ ∈ maximalIdeal R ^ N,
      @Filter.Tendsto ℕ R (fun M => ∑ n ∈ Finset.range M, PowerSeries.coeff n g * t₀ ^ n)
        Filter.atTop (@nhds R (maximalIdeal R).adicTopology (f t₀)) := by
  sorry

end OMA.S_mo_497031
