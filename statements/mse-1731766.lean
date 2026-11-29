import Mathlib

/-!
# A proposed short argument for the lonely runner conjecture

Source: https://math.stackexchange.com/questions/1731766
Credit: @dogaozden

Claim from the question. Runner `i` completes `m i` full laps of the unit track per unit of
time, the `m i` being pairwise distinct natural numbers with `gcd = 1`. Let `T_j` be the time
after which all runners other than `j` are back at the starting point. The asker claims:
"It is easy to notice that `∀ j ∃ n ∈ ℕ`: after time `n T_j` we get `d_j > 1/k`", where `d_j`
is the distance of runner `j` from the starting point (where all other runners then are),
and asks whether this reasoning is correct. If true, runner `j` would be lonely at time
`n T_j`.

Formalization notes.
* Positions are taken modulo `1`; the distance of a real `x` from the starting point is
  `|x - round x|`, the distance to the nearest integer.
* `T_j` is the first positive time at which every runner `i ≠ j` is at the start, i.e. the
  least common multiple of their lap times `1 / m i`, which equals
  `1 / gcd {m i : i ≠ j}`. (The question writes it as an lcm of the lap counts.)
* We state the weaker form `d_j ≥ 1/k` (the lonely-runner threshold), for `k ≥ 2` runners
  with positive pairwise distinct lap counts whose gcd is `1`.
-/

namespace OMA.S_mse_1731766

/-- Distance of `x` from the nearest integer (the starting point of the unit track). -/
noncomputable def distToStart (x : ℝ) : ℝ := |x - round x|

/-- The first time at which all runners other than `j` are back at the start. -/
noncomputable def returnTime {k : ℕ} (m : Fin k → ℕ) (j : Fin k) : ℝ :=
  1 / (((Finset.univ.erase j).gcd m : ℕ) : ℝ)

/-- The asker's claim: every runner `j` is at distance at least `1/k` from the start
(where all other runners are) at some multiple `n T_j` of the return time. -/
theorem main :
    ∀ (k : ℕ), 2 ≤ k → ∀ m : Fin k → ℕ, Function.Injective m → (∀ i, 0 < m i) →
      Finset.univ.gcd m = 1 →
      ∀ j : Fin k, ∃ n : ℕ, 0 < n ∧
        1 / (k : ℝ) ≤ distToStart ((m j : ℝ) * ((n : ℝ) * returnTime m j)) := by
  sorry

end OMA.S_mse_1731766
