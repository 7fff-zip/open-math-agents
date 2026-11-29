import Mathlib

/-!
# The integrable condition for distance function

Source: https://mathoverflow.net/questions/295261/the-integrable-condition-for-distance-function
Credit: @xor2k

The question (MathOverflow 295261) reads:
  Let Omega be an open bounded domain in R^n. We denote d(x) the distance from x to the
  boundary of Omega, that is d(x) := inf { ||x - y|| : y in boundary of Omega }.
  In the book of A.Kufner: Weighted Sobolev spaces, page 50, he claimed that (without any
  explanation): there always exists epsilon_0 > 0 such that
    integral over Omega of d^(-epsilon_0)(x) dx < infinity.
  I suspect this is not true. [...]
  My question: is the above statement is true for any open bounded domain?

What is stated: the claim of Kufner as quoted, for every n >= 1 and every open bounded domain.
It is false; the proof file is a disproof. The only answer on the page (score 2) already gives
a counterexample in the plane (a rectangle with infinitely many vertical slits accumulating at
one side); the disproof uses a domain of the same kind.

Reading choices:
* R^n is `EuclideanSpace ℝ (Fin n)` (Euclidean norm), with Lebesgue measure `volume`; n >= 1.
* A domain is a nonempty connected open set (`IsOpen` and `IsConnected`, the latter includes
  nonemptiness); bounded is `Bornology.IsBounded`.
* The boundary is `frontier Ω`, and d(x) is `Metric.infDist x (frontier Ω)`.
* The integral of the nonnegative function d^(-epsilon_0) is the Lebesgue integral
  `∫⁻ x in Ω, ENNReal.ofReal (d x ^ (-ε))`, and finiteness is `< ⊤`. (On Ω the distance d is
  positive, so the real power is the usual one.)
-/

namespace OMA.S_mo_295261

/-- The distance from `x` to the boundary of `Ω`. -/
noncomputable def d {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  Metric.infDist x (frontier Ω)

/-- Kufner's claim: for every open bounded domain `Ω` of `ℝ^n` there is `ε₀ > 0` such that
`∫_Ω d(x)^(-ε₀) dx < ∞`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ Ω : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∫⁻ x in Ω, ENNReal.ofReal (d Ω x ^ (-ε₀)) < ⊤ := by
  sorry

end OMA.S_mo_295261
