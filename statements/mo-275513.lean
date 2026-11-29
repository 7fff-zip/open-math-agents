import Mathlib

/-!
# Stable acute triangles in a grid

Source: https://mathoverflow.net/questions/275513

Credit: @max-otc

Claim: let lam N be the size of the largest subset of the N×N grid {1..N}² containing no acute three-tuple, where a three-tuple x1,x2,x3 is acute if for every choice of points y_i in the closed unit squares centred at x_i, the triangle y1 y2 y3 is acute. The question asks whether lam N = O(N^(1+ε)) for every ε > 0, and this file states that this holds.
Conventions: the grid is {1,...,N}×{1,...,N}. A triangle is acute iff all three vertex dot products are strictly positive, which also excludes degenerate triangles. Repeated points are never acute, so distinctness need not be imposed.
-/

namespace OMA.S_mo_275513

/-- Closed unit square centred at the lattice point x. -/
noncomputable def InSq (x : ℤ × ℤ) (y : ℝ × ℝ) : Prop :=
  |y.1 - (x.1 : ℝ)| ≤ 1 / 2 ∧ |y.2 - (x.2 : ℝ)| ≤ 1 / 2

/-- Dot product of two vectors in ℝ×ℝ. -/
noncomputable def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- The three lattice points form an acute three-tuple: every choice of points in their squares gives an acute triangle. -/
noncomputable def Acute (x1 x2 x3 : ℤ × ℤ) : Prop :=
  ∀ y1 y2 y3 : ℝ × ℝ, InSq x1 y1 → InSq x2 y2 → InSq x3 y3 →
    0 < dot (y2 - y1) (y3 - y1) ∧ 0 < dot (y1 - y2) (y3 - y2) ∧
    0 < dot (y1 - y3) (y2 - y3)

/-- The N×N grid {1..N}². -/
noncomputable def grid (N : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (1 : ℤ) N) ×ˢ (Finset.Icc (1 : ℤ) N)

/-- Size of the largest subset of the grid with no acute three-tuple. -/
noncomputable def lam (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (ℤ × ℤ), S ⊆ grid N ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ Acute a b c) ∧ S.card = k}

theorem main : ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop (fun N : ℕ => (lam N : ℝ)) (fun N : ℕ => (N : ℝ) ^ (1 + ε)) := by
  sorry

end OMA.S_mo_275513
