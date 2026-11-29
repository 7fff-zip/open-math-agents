import Mathlib

/-!
# OEIS A094777: number of legal positions in Go on an n X n board

Source: https://oeis.org/A094777
Credit: @max-otc

Claim (Tromp and Farnebäck's conjecture): there are constants A, B, L > 0 and p with 0 < p < 1 such that
a(n) = A * B^(2n) * L^(n^2) * (1 + O(n * p^n)).
Conventions: offset 1. A position assigns 0 (empty), 1 (black) or 2 (white) to each point of the n X n grid.
It is legal iff every maximal orthogonally connected monochromatic group of stones is adjacent to an empty point.
Not stated here: the proven result a(n) = (1 + o(1)) * L^(n^2).
-/

open Asymptotics Filter

namespace OMA.S_oeis_a094777

/-- Orthogonal adjacency on the n X n grid. -/
def adj {n : ℕ} (x y : Fin n × Fin n) : Prop :=
  (x.1.val = y.1.val ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
  (x.2.val = y.2.val ∧ (x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val))

/-- A position is legal if every stone's group has a liberty (an adjacent empty point). -/
def legal {n : ℕ} (s : Fin n × Fin n → Fin 3) : Prop :=
  ∀ x, s x ≠ 0 → ∃ y z,
    Relation.ReflTransGen (fun u v => adj u v ∧ s u = s x ∧ s v = s x) x y ∧
    adj y z ∧ s z = 0

/-- Number of legal Go positions on the n X n board. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {s : Fin n × Fin n → Fin 3 // legal s}

theorem main : ∃ A B L p : ℝ, 0 < A ∧ 0 < B ∧ 0 < L ∧ 0 < p ∧ p < 1 ∧
    (fun n : ℕ => (a n : ℝ) / (A * B ^ (2 * n) * L ^ (n ^ 2)) - 1) =O[atTop]
      (fun n : ℕ => (n : ℝ) * p ^ n) := by
  sorry

end OMA.S_oeis_a094777
