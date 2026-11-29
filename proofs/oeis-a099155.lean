import OMAStatements.S_oeis_a099155
import Mathlib

open OMA.S_oeis_a099155

namespace A099155Aux

/-- Vertices of a snake of length 98 in the 8-cube, as 8-bit codes. -/
def codes : List ℕ := [0, 16, 48, 176, 177, 185, 249, 248, 120, 88, 89, 81, 113, 97, 96, 224,
  192, 193, 129, 131, 130, 162, 34, 35, 51, 19, 27, 31, 95, 94, 126, 254, 255, 191, 183, 182,
  54, 22, 6, 7, 71, 69, 68, 84, 116, 244, 245, 229, 231, 230, 198, 214, 215, 211, 243, 242,
  114, 82, 66, 74, 106, 234, 235, 203, 207, 143, 142, 174, 46, 47, 111, 109, 108, 236, 204,
  220, 221, 157, 149, 148, 132, 164, 36, 37, 53, 61, 60, 28, 12, 13, 9, 41, 40, 168, 136, 152,
  154, 186, 58]

def snake : Fin 99 → Fin 8 → Bool := fun i b => (codes.getD i.val 0).testBit b.val

theorem snake_isSnake : IsSnake 8 98 snake := by
  unfold IsSnake QAdj
  refine ⟨?_, ?_⟩
  · intro i j h
    have : ∀ i j : Fin 99, snake i = snake j → i = j := by decide +kernel
    exact this i j h
  · decide +kernel

theorem bdd : BddAbove {l : ℕ | ∃ p : Fin (l + 1) → Fin 8 → Bool, IsSnake 8 l p} := by
  refine ⟨2 ^ 8, fun l ⟨p, hp, _⟩ => ?_⟩
  have := Fintype.card_le_of_injective p hp
  simp at this
  omega

end A099155Aux

open A099155Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a099155.main) := by
  intro h
  have h98 : 98 ≤ a 8 := le_csSup bdd ⟨snake, snake_isSnake⟩
  rw [h] at h98
  omega
