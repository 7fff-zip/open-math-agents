import Mathlib

/-!
# Basic properties of the conditional expectation in Banach spaces

Source: https://mathoverflow.net/questions/251598
Credit: @joaonevess

The question (quoted): "Let $E_1$ be a normed $\mathbb R$-vector space, $E_2$ be a separable
$\mathbb R$-Banach space, $(\Omega,\mathcal A,P)$ be a probability space,
$\mathcal F\subseteq\mathcal A$ be a $\sigma$-algebra of $\Omega$, $X$ be an
$\mathfrak L(E_1,E_2)$-valued random variable on $(\Omega,\mathcal A,P)$, $Y$ be an
$E_1$-valued random variable on $(\Omega,\mathcal A,P)$. I want to show, that if
$X\in\mathcal L^1(P,\mathfrak L(E_1,E_2))$, $XY\in\mathcal L^1(P,E_2)$ and $Y$ is
$\mathcal F$-measurable, then $E[XY\mid\mathcal F]=E[X\mid\mathcal F]\,Y$. [...] How can we
prove it in the more general case described here?"

The top answer (score 2) settles it: "The answer is yes in full generality" (it even drops the
separability of $E_2$ and the integrability of $XY$; we keep every hypothesis of the question).

How the notions are read:
* $\mathfrak L(E_1,E_2)$ is the space of bounded (continuous) linear maps `E₁ →L[ℝ] E₂` with the
  operator norm; it is a Banach space because $E_2$ is.
* A random variable with values in a normed space is a strongly measurable map (the measurability
  notion of the Bochner integral, which the question uses for $\mathcal L^1$; for a separable
  space it is the same as Borel measurability). "$Y$ is $\mathcal F$-measurable" is strong
  measurability with respect to $\mathcal F$.
* $\mathcal L^1(P, \cdot)$ is Bochner integrability (`Integrable`), $XY$ is
  `fun ω ↦ X ω (Y ω)`, and $E[\,\cdot\mid\mathcal F]$ is Mathlib's conditional expectation
  `P[· | F]`, defined up to a null set; so equation (1) is an equality almost everywhere.
* The types are in arbitrary universes.

Left out: the closing request ("I wonder if all the basic properties [...] generalize [...] I
would be happy if someone could give me a good reference"), which is a request for references
and not a precise claim.
-/

namespace OMA.S_mo_251598

open MeasureTheory

universe u v w

/-- Equation (1) of the question, under all of its hypotheses. -/
theorem main :
    ∀ (E₁ : Type u) (E₂ : Type v) [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
      [TopologicalSpace.SeparableSpace E₂]
      (Ω : Type w) [mA : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (F : MeasurableSpace Ω), F ≤ mA →
      ∀ (X : Ω → E₁ →L[ℝ] E₂) (Y : Ω → E₁),
        StronglyMeasurable X → StronglyMeasurable Y →
        Integrable X P → Integrable (fun ω ↦ X ω (Y ω)) P → StronglyMeasurable[F] Y →
        P[fun ω ↦ X ω (Y ω) | F] =ᵐ[P] fun ω ↦ (P[X | F] ω) (Y ω) := by
  sorry

end OMA.S_mo_251598
