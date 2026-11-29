import Mathlib

open Filter
open scoped Topology

namespace OMA.S_arxiv_2006_11634

noncomputable def step (x : ℝ) : ℝ :=
  if Int.fract x < (1 : ℝ) / 2 then x / 2 else (3 * x + 1) / 2

def floorCycle : Fin 29 → ℤ :=
  ![1, 2, 4, 7, 11, 18, 9, 4, 7, 3, 5, 9, 4, 7, 11,
    18, 9, 4, 7, 3, 6, 3, 1, 2, 4, 7, 3, 6, 3]

/-- Conjecture 2 for the fractional Collatz iteration on real seeds. -/
theorem main :
    ∀ x : ℝ,
      Tendsto (fun n : ℕ => (step^[n]) x) atTop (𝓝 0) ∨
      ∃ N : ℕ, ∀ m : ℕ,
        Int.floor ((step^[N + m]) x) =
          floorCycle ⟨m % 29, Nat.mod_lt m (by decide)⟩ := by
  sorry

end OMA.S_arxiv_2006_11634
