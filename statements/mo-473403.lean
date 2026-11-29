import Mathlib

namespace OMA.S_mo_473403

open Filter
open scoped Topology

noncomputable def lorentzNormSq (x : ℝ × List ℝ) : ℝ :=
  x.1 ^ 2 - (x.2.map fun v => v ^ 2).sum

noncomputable def lorentzProduct (x y : ℝ × List ℝ) : ℝ :=
  x.1 * y.1 - (x.2.zipWith (· * ·) y.2).sum

/-- A geodesic step uses a fresh spatial coordinate, zero in all prior
points. In the hyperboloid model its endpoint is cosh(t) times the old
point plus sinh(t) times the unit tangent in the new coordinate. -/
noncomputable def step (t : ℝ) (x : ℝ × List ℝ) : ℝ × List ℝ :=
  (Real.cosh t * x.1, Real.sinh t :: x.2.map fun v => Real.cosh t * v)

noncomputable def walk (a : ℕ → ℝ) : ℕ → ℝ × List ℝ
  | 0 => (1, [])
  | n + 1 => step (a n) (walk a n)

/-- The average is over the equally likely, independent sign choices. -/
noncomputable def rademacherMoment (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ s : Fin n → Bool, Real.exp (∑ i : Fin n, if s i then a i else -a i)) / (2 : ℝ) ^ n

/-- The endpoint of each finite orthogonal walk lies on the positive
unit hyperboloid. The Lorentz product with the previous point gives the
cosh of the step length, and its time coordinate gives the Rademacher
moment. For square-summable steps these moments converge.
The sequence a specifies signed step lengths, including any scaling
by the moment-generating parameter.
Source: https://mathoverflow.net/questions/473403 -/
theorem main :
    ∀ a : ℕ → ℝ, Summable (fun i => (a i) ^ 2) →
      (∀ n : ℕ,
        let x := walk a n
        lorentzNormSq x = 1 ∧ 0 < x.1 ∧
          lorentzProduct (x.1, 0 :: x.2) (walk a (n + 1)) = Real.cosh (a n) ∧
          x.1 = rademacherMoment a n) ∧
      ∃ r : ℝ, 0 ≤ r ∧ Tendsto (rademacherMoment a) atTop (𝓝 (Real.cosh r)) := by
  sorry

end OMA.S_mo_473403
