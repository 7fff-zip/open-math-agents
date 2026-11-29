import Mathlib

open Filter
open scoped Topology

namespace OMA.S_arxiv_2209_11319

abbrev Vertex (r c : ℕ) := Fin r × Fin c

abbrev Partners (r c : ℕ) := Vertex r c → Vertex r c

/-- A perfect matching is an involution pairing vertices from different parts. -/
def IsMatching {r c : ℕ} (f : Partners r c) : Prop :=
  Function.Involutive f ∧ ∀ v, (f v).1 ≠ v.1

/-- Count all matchings avoiding the deleted matching, divided by all matchings. -/
noncomputable def avoidance {r c : ℕ} (M : Partners r c) : ℝ :=
  ({f : Partners r c | IsMatching f ∧ ∀ v, f v ≠ M v}.ncard : ℝ) /
    ({f : Partners r c | IsMatching f}.ncard : ℝ)

noncomputable def predicted (r : ℕ) : ℝ :=
  Real.exp (-(r : ℝ) / (2 * (r : ℝ) - 2))

/-- Conjecture 1 of https://arxiv.org/abs/2209.11319, established in https://arxiv.org/abs/2211.01872. -/
theorem main :
    ∀ r : ℕ → ℕ, (∀ n, 2 ≤ r n ∧ r n ∣ 2 * n) →
      ∀ M : (n : ℕ) → Partners (r n) (2 * n / r n),
        (∀ n, IsMatching (M n)) →
        Tendsto (fun n => avoidance (M n) / predicted (r n)) atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2209_11319
