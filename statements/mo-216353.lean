import Mathlib

/-!
# Bound for the generalised Rényi dimension of a measure

Source: https://mathoverflow.net/questions/216353
Credit: @joaonevess

The question. For a measure `μ` on `ℝ^d` and `r > 0`, let `𝓜_r` be the set of cubes
`[j₁ r, (j₁+1) r) × ⋯ × [j_d r, (j_d+1) r)` with `j₁, …, j_d ∈ ℤ`. For `q > 1` the generalised
`q`-dimension (generalised Rényi dimension) is
`d_q(μ) := lim_{r → 0} log (∑_{C ∈ 𝓜_r} μ(C)^q) / ((q-1) log r)` when this limit exists.
"I would like to know if `d_q(μ)` admits any simple upper bounds in terms of the dimension of the
support of `μ`. I have worked out some simple examples which suggest to me that the box dimension
of the support might be such a bound, but it is not obvious to me how to prove this ... Can anyone
provide me with a reference or counterexample?"

The precise question is therefore: is `d_q(μ) ≤ dim_B (supp μ)` always? The answer posted on the
page (score 2) settles it positively: with `N(r)` the number of cubes of `𝓜_r` of positive
measure, the power-mean inequality `∑ pᵢ^q ≥ n^{1-q} (∑ pᵢ)^q` gives, for `0 < r < 1`,
`log ∑ μ(C)^q / ((q-1) log r) ≤ log N(r) / (-log r) + (q/(q-1)) log μ(ℝ^d) / log r`, and the
right-hand side tends to the box dimension of the support.

How every notion is read.
* `ℝ^d` is `Fin d → ℝ` (every `d`, including `d = 0`); its σ-algebra is the Borel one. The cubes
  are exactly the half-open cubes of the question (`meshCube`).
* `μ` is a finite Borel measure. This is what makes `∑_{C ∈ 𝓜_r} μ(C)^q` a real number, so that
  the quotient in the definition of `d_q` is a real number at all (the answer normalises
  `μ(ℝ^d) = 1`). Nothing is lost: if the support is bounded, the finitely many cubes that meet it
  carry all of `μ`, so a measure that is not finite gives `∑ μ(C)^q = +∞` for every `r`, the
  quotient is `-∞` for `r < 1`, and the bound holds trivially.
* The support is Mathlib's `Measure.support` (the points all of whose neighbourhoods have
  positive measure), i.e. the usual closed support.
* The box dimension is defined for nonempty bounded sets, so the support is assumed nonempty and
  bounded. It is taken in its mesh-cube form (one of the standard equivalent definitions, e.g.
  Falconer, *Fractal Geometry*, §3.1): `dim_B F = lim_{r → 0} log N_r(F) / (-log r)` where
  `N_r(F)` is the number of cubes of `𝓜_r` that meet `F` (`meshCount`); the cubes are the
  half-open cubes of the question, which changes `N_r(F)` by at most a factor `3^d` and not the
  limit.
* "`d_q(μ)` exists" and "the box dimension exists" are read as the two limits over `r → 0⁺`
  existing in `ℝ` (the last two hypotheses of `main`, with values `D` and `B`); the claim is
  `D ≤ B`. `log` is `Real.log`.

Sanity check (by hand): for the Dirac mass at a point both quotients are identically `0` for
`0 < r < 1` (one cube of measure `1`, one cube meeting the support), so `D = B = 0` and the
hypotheses are satisfiable; for Lebesgue measure on `[0,1]^d` both limits are `d`.
-/

namespace OMA.S_mo_216353

open MeasureTheory Filter Topology

/-- The half-open cube `[j₁ r, (j₁+1) r) × ⋯ × [j_d r, (j_d+1) r)` of `𝓜_r`. -/
def meshCube (d : ℕ) (r : ℝ) (j : Fin d → ℤ) : Set (Fin d → ℝ) :=
  {x | ∀ i, (j i : ℝ) * r ≤ x i ∧ x i < ((j i : ℝ) + 1) * r}

/-- `∑_{C ∈ 𝓜_r} μ(C)^q`. -/
noncomputable def cubeMomentSum (d : ℕ) (μ : Measure (Fin d → ℝ)) (q r : ℝ) : ℝ :=
  ∑' j : Fin d → ℤ, (μ.real (meshCube d r j)) ^ q

/-- `N_r(F)`: the number of cubes of `𝓜_r` that meet `F`. -/
noncomputable def meshCount (d : ℕ) (F : Set (Fin d → ℝ)) (r : ℝ) : ℕ :=
  {j : Fin d → ℤ | (meshCube d r j ∩ F).Nonempty}.ncard

/-- For every finite Borel measure `μ` on `ℝ^d` with nonempty bounded support and every `q > 1`:
if `d_q(μ) = D` exists and the box dimension `B` of the support exists, then `D ≤ B`. -/
theorem main : ∀ (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (q D B : ℝ), 1 < q →
    Bornology.IsBounded μ.support → μ.support.Nonempty →
    Tendsto (fun r => Real.log (cubeMomentSum d μ q r) / ((q - 1) * Real.log r))
      (𝓝[>] 0) (𝓝 D) →
    Tendsto (fun r => Real.log (meshCount d μ.support r) / (-Real.log r)) (𝓝[>] 0) (𝓝 B) →
    D ≤ B := by
  sorry

end OMA.S_mo_216353
