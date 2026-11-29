import Mathlib

/-!
# A Generalization of Hadamard?

Source: https://mathoverflow.net/questions/63936 (dick lipton, 4 May 2011).
Credit: @Aryan-Poonacha

The question: let `F(x,y) = (f(x,y), g(x,y))` be a polynomial map from `ℝ²` to `ℝ²` that is
locally at most `k`-to-1. If `F` is proper, Hadamard's theorem gives for `k = 1` that `F` is
globally one-to-one. What happens for `k = 2`? Is the map, for example, `k`-to-1?

The definite question is the last one, stated here for `k = 2`. Its reading follows the case
`k = 1` it generalizes, where the conclusion is that `F` is globally one-to-one (at most one
point in every fibre): must a proper polynomial map that is locally at most 2-to-1 be globally
at most 2-to-1, that is, have at most two points in every fibre? As in the question and its
answer, locally means in the source: every point of `ℝ²` has a neighbourhood on which `F`
takes each value at most twice. Proper means that the preimage of every compact set is
compact. `ℝ²` is `ℝ × ℝ` with its usual topology.

Not stated here: the open invitation to describe other global behaviour of such maps.
-/

namespace OMA.S_mo_63936

/-- `F` is a polynomial map: both coordinates are real polynomials in `x` and `y`. -/
def IsPolynomialMap (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∃ f g : MvPolynomial (Fin 2) ℝ, ∀ x y : ℝ,
    F (x, y) = (MvPolynomial.eval ![x, y] f, MvPolynomial.eval ![x, y] g)

/-- `F` is proper: the preimage of every compact set is compact. -/
def IsProper (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → IsCompact (F ⁻¹' K)

/-- `F` is locally (in the source) at most `k`-to-1: every point `p` has a neighbourhood `U`
such that every value `q` is taken at most `k` times on `U`. -/
def LocallyAtMost (k : ℕ) (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ p : ℝ × ℝ, ∃ U ∈ nhds p, ∀ q : ℝ × ℝ, (U ∩ F ⁻¹' {q}).encard ≤ k

/-- `F` is globally at most `k`-to-1: every value `q` is taken at most `k` times. -/
def GloballyAtMost (k : ℕ) (F : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ∀ q : ℝ × ℝ, (F ⁻¹' {q}).encard ≤ k

/-- Every proper polynomial map `ℝ² → ℝ²` that is locally at most 2-to-1 is globally at most
2-to-1. -/
theorem main :
    ∀ F : ℝ × ℝ → ℝ × ℝ, IsPolynomialMap F → IsProper F → LocallyAtMost 2 F →
      GloballyAtMost 2 F := by
  sorry

end OMA.S_mo_63936
