import Mathlib

/-!
# Density of the solutions of P(G; z) = c over all graphs

Source: https://mathoverflow.net/questions/167928
Credit: Sudharsan Rajendiran

Sokal proved that the chromatic roots of finite simple graphs are dense in `ℂ`. The question asks
whether, for every fixed `c ∈ ℂ`, the set of all `z ∈ ℂ` with `P(G; z) = c` for some finite simple
graph `G` is dense in `ℂ`, where `P(G; z)` is the chromatic polynomial of `G`. We state the
affirmative answer.

Conventions:
- A finite simple graph is `G : SimpleGraph (Fin n)` for some `n`.
- The chromatic polynomial `P(G; ·)` is characterized as the polynomial `p : Polynomial ℂ` with
  `p.eval m = Nat.card (G.Coloring (Fin m))` (the number of proper colorings with `m` colors) for
  every `m : ℕ`; such a polynomial exists and is unique (two polynomials agreeing at all natural
  numbers are equal), so quantifying over such `p` is faithful.
- Density is phrased with balls: every `z` and every `ε > 0` admit a solution `w` with
  `‖w - z‖ < ε`.
-/

namespace OMA.S_mo_167928

/-- `p` is the chromatic polynomial of `G`: it counts proper `m`-colorings at every `m : ℕ`. -/
def IsChromaticPoly {n : ℕ} (G : SimpleGraph (Fin n)) (p : Polynomial ℂ) : Prop :=
  ∀ m : ℕ, p.eval (m : ℂ) = (Nat.card (G.Coloring (Fin m)) : ℂ)

/-- For every `c ∈ ℂ`, the solutions of `P(G; z) = c`, over all finite simple graphs `G`, are
dense in `ℂ`. -/
theorem main : ∀ c z : ℂ, ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (p : Polynomial ℂ),
    IsChromaticPoly G p ∧ ∃ w : ℂ, ‖w - z‖ < ε ∧ p.eval w = c := by
  sorry

end OMA.S_mo_167928
