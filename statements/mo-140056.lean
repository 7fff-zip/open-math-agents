import Mathlib

/-!
# Proof of a statement from Steele's "Probability theory and combinatorial optimization"

Source: https://mathoverflow.net/questions/140056
Credit: @joaonevess

The question quotes a claim from Section 2.2 of Steele's book: "for a set of `n` points
`{X_1, ..., X_n}` independent and uniformly distributed in `[0,1]^2`, there exists a constant
`c > 0` such that `E min{ |X_i - X_j| : X_i, X_j ∈ {X_1, ..., X_n} } ≥ c / √n`", and asks for a
proof or a reference, adding "I would think the lower bound would be `c/n` because there are
`n(n-1)/2` total pairs". So the yes/no question is whether this claim holds; `main` states the
claim exactly as quoted.

The answer to the question (the tubular-neighbourhood computation: the probability that the
minimum is below `x` is of order `n^2 x^2`) shows that the expected minimum distance is of
order `1/n`, so it is `o(1/√n)` and the claim is false. Accordingly the claim is settled by
`OMA.disproof`: for every `c > 0` some `n` and the standard product model give
`E min < c / √n` (proved there with an `m × m` grid of cells and a birthday bound on the
probability that all `n` points fall into distinct cells).

How the notions are read:
* the points: random variables `X 0, ..., X (n-1)` on an arbitrary probability space `(Ω, P)`
  with values in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`, mutually independent
  (`iIndepFun`), each uniformly distributed on `[0,1]^2` (`pdf.IsUniform` with respect to
  Lebesgue measure, i.e. its law is Lebesgue measure restricted to the square and normalized);
* `|X_i - X_j|` is the Euclidean distance, and the minimum is over pairs of distinct indices
  `i ≠ j` (a pair `i = j` would make every minimum `0`); `minDist` is that minimum;
* `E` is the integral over `P`; the minimum is a measurable function of the points and lies in
  `[0, √2]` almost surely, so the integral is the genuine expectation;
* "there exists a constant `c > 0`" with `c` independent of `n`, the bound being asserted for
  every number of points `n ≥ 2` (for `n ≤ 1` there is no pair and no minimum).

Data check (Monte Carlo, not part of the proof): the empirical mean of the minimum distance is
about `0.075, 0.0069, 0.00072, 0.000068` for `n = 10, 100, 1000, 10000`, so `n · E` stays near
`0.7` while `√n · E` tends to `0`.
-/

namespace OMA.S_mo_140056

open MeasureTheory ProbabilityTheory

/-- The unit square `[0,1]^2` in the Euclidean plane. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1}

/-- The smallest distance `|x_i - x_j|` over pairs of distinct indices `i ≠ j`. -/
noncomputable def minDist {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⨅ p : {p : Fin n × Fin n // p.1 ≠ p.2}, dist (x p.1.1) (x p.1.2)

/-- Steele's claim as quoted in the question: some `c > 0` satisfies
`E min_{i ≠ j} |X_i - X_j| ≥ c / √n` for every `n ≥ 2` and all independent `X_1, ..., X_n`
uniformly distributed in `[0,1]^2`. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ X : Fin n → Ω → EuclideanSpace ℝ (Fin 2),
      iIndepFun X P → (∀ i, pdf.IsUniform (X i) unitSquare P) →
      c / Real.sqrt n ≤ ∫ ω, minDist (fun i => X i ω) ∂P := by
  sorry

end OMA.S_mo_140056
