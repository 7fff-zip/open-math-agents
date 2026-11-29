import FormalConjectures.ErdosProblems.«96»

-- Reduction Erdos96.erdos_96.R1 of Erdős Problem 96
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Origin-anchored ordered-pair coordinate reduction of Erdős Problem 96

For every convex-independent set `A ⊆ ℝ²` of `n ≥ 1` points:
1. Enumerating `A` as `P : Fin n → ℝ²` and translating by `-P 0` anchors `(x 0, y 0) = (0, 0)`
   while preserving all pairwise distances and convex independence.
2. The map `(i, j) ↦ s(P i, P j)` establishes a bijection between ordered pairs `(i, j)` with
   `i < j` and `(x i - x j) ^ 2 + (y i - y j) ^ 2 = 1` and the `Sym2` unit-distance pairs counted
   by `unitDistNum A`.
3. Eliminating `sSup` (`maxConvexUnitDistances`), `=O[atTop]`, `ℝ²`, `Sym2`, `dist`, and
   `convexHull` yields a pure coordinate bound `≤ C * n` for a single integer constant `C : ℕ`.
-/

namespace OMA.R_Erdos96_erdos_96_R1

open Filter

/-- Bridge: `sSup` elimination, translation anchoring, `Sym2`-to-ordered-pair bijection, and
barycentric `ConvexIndep` unpacking reduce `Erdos96.erdos_96` to a linear bound on ordered unit
pairs in origin-anchored planar coordinates. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ),
    x ⟨0, by omega⟩ = 0 → y ⟨0, by omega⟩ = 0 →
    (∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j) →
    (∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
      ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i) →
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (x p.1 - x p.2) ^ 2 + (y p.1 - y p.2) ^ 2 = 1).card ≤ C * n) →
  (fun n => (Erdos96.maxConvexUnitDistances n : ℝ)) =O[atTop] fun n => (n : ℝ)

/-- Open core: there exists `C : ℕ` such that every origin-anchored convex-independent configuration
of `n ≥ 1` distinct points `(x i, y i) ∈ ℝ²` (`(x 0, y 0) = (0, 0)`) has at most `C * n` ordered
pairs `(i, j)` with `i < j` and `(x i - x j) ^ 2 + (y i - y j) ^ 2 = 1`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (hn : 1 ≤ n) (x y : Fin n → ℝ),
    x ⟨0, by omega⟩ = 0 → y ⟨0, by omega⟩ = 0 →
    (∀ i j : Fin n, i ≠ j → x i ≠ x j ∨ y i ≠ y j) →
    (∀ i : Fin n, ∀ w : Fin n → ℝ, (∀ j, 0 ≤ w j) → (∑ j, w j = 1) → w i = 0 →
      ∑ j, w j * x j ≠ x i ∨ ∑ j, w j * y j ≠ y i) →
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 < p.2 ∧ (x p.1 - x p.2) ^ 2 + (y p.1 - y p.2) ^ 2 = 1).card ≤ C * n

theorem main : H1 → H2 → type_of% @Erdos96.erdos_96 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos96_erdos_96_R1
