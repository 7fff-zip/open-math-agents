import Mathlib

/-!
# OEIS A126764: L-convex polyominoes, asymptotic conjecture

Source: https://oeis.org/A126764

Credit: @max-otc

Conjecture (Guttmann and Kotesovec, 2021): a(n) ~ c * exp(Pi*sqrt(13*n/6)) / n^(3/2) with c = 13*sqrt(2)/768.
Here a(n) is the number of fixed L-convex polyominoes with n cells (offset 0, a(0) = 1).
A polyomino is a finite set of cells in Z^2, counted up to translation by the normalization min x = 0 and min y = 0.
It is L-convex if any two cells p, q are joined by an L-shaped path (at most one turn) inside the set, via corner (q.1,p.2) or (p.1,q.2).
-/

namespace OMA.S_oeis_a126764

/-- Any two cells are joined by a path inside S with at most one change of direction. -/
def IsLConvex (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S,
    ((∀ x ∈ Set.uIcc p.1 q.1, (x, p.2) ∈ S) ∧ (∀ y ∈ Set.uIcc p.2 q.2, (q.1, y) ∈ S)) ∨
    ((∀ y ∈ Set.uIcc p.2 q.2, (p.1, y) ∈ S) ∧ (∀ x ∈ Set.uIcc p.1 q.1, (x, q.2) ∈ S))

/-- Normalized under translation: all coordinates nonnegative, and minimum x and minimum y are 0
(for nonempty sets). -/
def IsNormalized (S : Finset (ℤ × ℤ)) : Prop :=
  (∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
  (S.Nonempty → (∃ p ∈ S, p.1 = 0) ∧ (∃ p ∈ S, p.2 = 0))

/-- Number of fixed L-convex polyominoes with n cells. -/
noncomputable def a (n : ℕ) : ℕ :=
  {S : Finset (ℤ × ℤ) | S.card = n ∧ IsNormalized S ∧ IsLConvex S}.ncard

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (13 * Real.sqrt 2 / 768) * Real.exp (Real.pi * Real.sqrt (13 * (n : ℝ) / 6))
        / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
  sorry

end OMA.S_oeis_a126764
