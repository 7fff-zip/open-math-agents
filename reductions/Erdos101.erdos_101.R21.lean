import FormalConjectures.ErdosProblems.«101»

/-!
# Erdős 101 through `K_{2,3}` (3-theta) supersaturation of four-point lines (`R21`)

A *nondegenerate `K_{2,3}` (3-theta) of four-point lines* in a finite point set `S ⊆ ℝ²` is an
ordered 5-tuple `(a, c, b₁, b₂, b₃)` of points of `S` with `b₁, b₂, b₃` pairwise distinct and
each forming a nondegenerate 2-path `(a, bᵢ, c)` of four-point lines (`a ≠ bᵢ`, `bᵢ ≠ c`,
`a ≠ c`, `line[ℝ, a, bᵢ], line[ℝ, bᵢ, c] ∈ linesWithPointsFor 4 S`, and
`line[ℝ, a, bᵢ] ≠ line[ℝ, bᵢ, c]`).

We split `Erdos101.erdos_101` into:
1. `H1` (Kővári–Sós–Turán `K_{2,3}` supersaturation): if `S` has at least `δ |S|²` four-point
   lines, then Cauchy–Schwarz gives `Ω(δ² |S|³)` nondegenerate 2-paths and cubic Hölder over
   endpoint pairs `(a, c) ∈ S²` forces at least `c(δ) |S|⁵` nondegenerate `K_{2,3}` tuples.
2. `H2` (open core at positive 5-uniform density): with no five collinear points, the number of
   nondegenerate `K_{2,3}` tuples of four-point lines is `o(|S|⁵)`.

`H2` follows directly from `Erdos101.erdos_101`, since every tuple determines a four-point line
`ab₁` (`≤ 12` choices of `(a, b₁)`) together with `(c, b₂, b₃) ∈ S³`, giving at most
`12 |S|³ |L_4(S)| = o(|S|⁵)` tuples.
-/

namespace OMA.R_Erdos101_erdos_101_R21

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Kővári–Sós–Turán `K_{2,3}` supersaturation: quadratically many four-point lines force
`Ω(|S|⁵)` nondegenerate `K_{2,3}` (3-theta) configurations of four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 5 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (a, c', b1, b2, b3) := q
        a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
        a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
        line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
        line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
        line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ)

/-- Open core: with no five collinear points, the nondegenerate `K_{2,3}` configurations of
four-point lines have vanishing density `o(|S|⁵)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (a, c', b1, b2, b3) := q
      a ≠ c' ∧ b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
      a ≠ b1 ∧ b1 ≠ c' ∧ a ≠ b2 ∧ b2 ≠ c' ∧ a ≠ b3 ∧ b3 ≠ c' ∧
      line[ℝ, a, b1] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b1, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b1] ≠ line[ℝ, b1, c'] ∧
      line[ℝ, a, b2] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b2, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b2] ≠ line[ℝ, b2, c'] ∧
      line[ℝ, a, b3] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, b3, c'] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a, b3] ≠ line[ℝ, b3, c'])).card : ℝ) < c * (S.card : ℝ) ^ 5

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro count sparse
  apply IsLittleO.of_bound
  intro ε ep
  obtain ⟨c, cpos, N, hcount⟩ := count ε ep
  obtain ⟨M, hsparse⟩ := sparse c cpos
  filter_upwards [eventually_ge_atTop (max N M)] with n large
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨U, uc, finite, cap, rfl⟩
    have eq : ((finite.toFinset : Finset ℝ²) : Set ℝ²) = U := finite.coe_toFinset
    have sc : finite.toFinset.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
    apply Nat.le_floor
    by_contra hlt
    have dense : ε * (n : ℝ) ^ 2 < ((linesWithPointsFor 4 U).ncard : ℝ) := lt_of_not_ge hlt
    have h1 := hcount finite.toFinset (sc ▸ (le_max_left ..).trans large)
      (by rw [eq, sc]; exact dense.le)
    have h2 := hsparse finite.toFinset (sc ▸ (le_max_right ..).trans large)
      (by rw [eq]; exact cap)
    exact absurd h1 (not_le.mpr h2)
  exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R21
