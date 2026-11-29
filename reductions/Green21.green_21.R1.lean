import FormalConjectures.GreensOpenProblems.«21»

/-!
# Green's Problem 21 (Rado's boundedness conjecture): split off equations in at most two variables

With at most two variables the boundedness is elementary. One coefficient: `a x = 0` has no
positive solution. Two coefficients `a₁, a₂` failing Rado's condition: if they have the same sign
there is no positive solution; otherwise every solution satisfies `|a₁| x = |a₂| y` with
`|a₁| ≠ |a₂|`, so for a prime `ℓ` whose exponents in `|a₁|` and `|a₂|` differ by `e > 0`, the
`ℓ`-adic valuations of `x` and `y` differ by exactly `e`, and colouring `n` by the parity of
`v_ℓ(n) / e` leaves no monochromatic solution. So two colours always suffice (H1).
H2 is the remaining problem for `k ≥ 3`: `k = 3` is the Fox–Kleitman theorem, `k ≥ 4` is open.
-/

-- Credit: @dogaozden

namespace OMA.R_Green21_green_21_R1

open Green21

/-- Equations in at most two variables that fail Rado's condition need at most two colours. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℤ), k ≤ 2 → ¬ RadoCondition a → minColours a ≤ 2

/-- Rado's boundedness conjecture for three or more variables. -/
def H2 : Prop :=
  ∃ B : ℕ → ℕ, ∀ (k : ℕ) (a : Fin k → ℤ), 3 ≤ k → ¬ RadoCondition a → minColours a ≤ B k

theorem main : H1 → H2 → type_of% @Green21.green_21 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h2
  refine ⟨fun k => if k ≤ 2 then 2 else B k, fun k a ha => ?_⟩
  by_cases hk : k ≤ 2
  · simp only [hk, if_true]
    exact h1 k a hk ha
  · simp only [hk, if_false]
    exact hB k a (by omega) ha

end OMA.R_Green21_green_21_R1
