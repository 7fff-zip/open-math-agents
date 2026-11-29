import Mathlib

/-!
# The first eleven lucky numbers

Source: https://mathoverflow.net/questions/437377
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the stated first eleven lucky numbers by tracking the infinite list
after each deletion stage. Positions in the formalization are zero-based.
After removing every dth entry, new position i corresponds to old position
i + ⌊i/(d−1)⌋. The theorem shows the first eleven positions stabilize.
-/

namespace OMA.S_mo_437377

def stage : ℕ → ℕ → ℕ
  | 0, i => 2*i + 1
  | k+1, i => stage k (i + i / (stage k (k+1) - 1))

def listed : Fin 11 → ℕ := ![1, 3, 7, 9, 13, 15, 21, 25, 31, 33, 37]

theorem main : ∀ k : ℕ, 5 ≤ k → ∀ i : Fin 11, stage k i.val = listed i := by
  sorry

end OMA.S_mo_437377