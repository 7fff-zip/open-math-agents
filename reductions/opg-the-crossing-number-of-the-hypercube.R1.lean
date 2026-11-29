import OMAStatements.S_opg_the_crossing_number_of_the_hypercube

-- Reduction opg-the-crossing-number-of-the-hypercube.R1 of The Crossing Number of the Hypercube
-- Credit: @julianibarz
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_opg_the_crossing_number_of_the_hypercube_R1

open Filter Topology OMA.S_opg_the_crossing_number_of_the_hypercube

/-- Upper bound: `cr(Q_d) ≤ (5/32) 4^d` for every `d`. Known: L. Faria and C. M. H. de Figueiredo,
On Eggleton and Guy's conjectured upper bound for the crossing number of the n-cube,
Math. Slovaca 50 (2000) 271-287, give a drawing of `Q_d` with
`(5/32) 4^d - floor((d^2+1)/2) 2^(d-2)` crossings (see also Faria, Figueiredo, Sykora, Vrt'o,
J. Graph Theory 59 (2008)). Only the weaker bound below is needed. -/
def H1 : Prop := ∀ d : ℕ, (cr (hypercube d) : ℝ) ≤ 5 / 32 * 4 ^ d

/-- Asymptotic lower bound: for every `ε > 0`, eventually `cr(Q_d) ≥ (5/32 - ε) 4^d`.
This is the open half of the Erdos-Guy conjecture (best known: about `4^d / 20`,
Sykora and Vrt'o 1993). -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in atTop, (5 / 32 - ε) * 4 ^ d ≤ (cr (hypercube d) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_crossing_number_of_the_hypercube.main := by
  intro h1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h2 (ε / 2) (by linarith))
  refine ⟨N, fun d hd => ?_⟩
  have hpos : (0 : ℝ) < 4 ^ d := by positivity
  have hu : (cr (hypercube d) : ℝ) / 4 ^ d ≤ 5 / 32 := by
    rw [div_le_iff₀ hpos]; exact h1 d
  have hl : 5 / 32 - ε / 2 ≤ (cr (hypercube d) : ℝ) / 4 ^ d := by
    rw [le_div_iff₀ hpos]; exact hN d hd
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_opg_the_crossing_number_of_the_hypercube_R1
