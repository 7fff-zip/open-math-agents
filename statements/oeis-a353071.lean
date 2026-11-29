import Mathlib

/-!
# OEIS A353071: Most clicks on solvable square Lights Out boards

Sources: https://oeis.org/A353071 and https://oeis.org/A159257

A press toggles its own cell and the four orthogonal neighbors that
lie on the board. The largest minimum press count is taken over the
outputs of the toggle matrix, which are exactly the solvable boards.
-/

namespace OMA.S_oeis_a353071

abbrev Cell (n : ℕ) := Fin n × Fin n

def toggleMatrix (n : ℕ) : Matrix (Cell n) (Cell n) (ZMod 2) :=
  fun x y =>
    if Nat.dist x.1.val y.1.val + Nat.dist x.2.val y.2.val ≤ 1 then 1 else 0

noncomputable def nullity (n : ℕ) : ℕ :=
  Module.finrank (ZMod 2) ((toggleMatrix n).toLin').ker

def weight {n : ℕ} (presses : Cell n → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun c => presses c ≠ 0)).card

noncomputable def worstCost (n : ℕ) : ℕ :=
  sSup (Set.range (fun a : Cell n → ZMod 2 =>
    sInf {k : ℕ | ∃ b : Cell n → ZMod 2,
      (toggleMatrix n).mulVec b = (toggleMatrix n).mulVec a ∧ weight b = k}))

theorem main :
    ∀ n : ℕ, 0 < n →
      (nullity n = 2 → ∃ k : ℕ, n + 1 = 6 * k ∧ worstCost n = 26 * k ^ 2 - 12 * k + 1) ∧
      (nullity n = 4 → ∃ k : ℕ, n + 1 = 5 * k ∧ worstCost n = 17 * k ^ 2 - 10 * k) ∧
      (nullity n = 6 → ∃ k : ℕ, n + 1 = 12 * k ∧ worstCost n = 88 * k ^ 2 - 24 * k + 1) ∧
      (nullity n = 8 →
        ((∃ k : ℕ, n + 1 = 10 * k) ∨ (∃ k : ℕ, n + 1 = 17 * k)) ∧
        (∀ k : ℕ, n + 1 = 10 * k → worstCost n = 60 * k ^ 2 - 20 * k - 3) ∧
        (∀ k : ℕ, n + 1 = 17 * k → worstCost n = 161 * k ^ 2 - 34 * k - 3)) ∧
      (nullity n = 10 → ∃ k : ℕ, n + 1 = 30 * k ∧ worstCost n = 506 * k ^ 2 - 60 * k - 3) := by
  sorry

end OMA.S_oeis_a353071
