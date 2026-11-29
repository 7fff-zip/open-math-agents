import FormalConjectures.ErdosProblems.«101»

/-!
# Erdős 101 through 4-pencil (concurrent quadruple of four-point lines) supersaturation (`R17`)

A *rich 4-star* in a finite point set `S ⊆ ℝ²` is an ordered 5-tuple `(b, a₁, a₂, a₃, a₄)` of
points of `S` such that `a₁, a₂, a₃, a₄` each differ from `b` and lie on four pairwise distinct
four-point lines of `S` passing through `b`.

We split `Erdos101.erdos_101` into:
1. `H1` (quartic Cauchy–Schwarz supersaturation): if `S` has at least `δ |S|²` four-point lines,
   then `S` contains at least `c(δ) |S|⁵` rich 4-stars.
2. `H2` (open core at positive 5-uniform density): with no five collinear points, the number of
   rich 4-stars is `o(|S|⁵)`.

`H2` follows directly from `Erdos101.erdos_101`, since every rich 4-star determines a four-point
line `a₁b` (`≤ 12` choices of `(b, a₁)`) together with `(a₂, a₃, a₄) ∈ S³`, giving at most
`12 |S|³ |L_4(S)| = o(|S|⁵)` tuples.
-/

namespace OMA.R_Erdos101_erdos_101_R17

open EuclideanGeometry Filter Asymptotics
open scoped Classical

/-- Quartic Cauchy–Schwarz supersaturation: quadratically many four-point lines force `Ω(|S|⁵)`
rich 4-stars (concurrent quadruples of distinct four-point lines through a common point). -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card →
    δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard →
    c * (S.card : ℝ) ^ 5 ≤
      (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
        let (b, a1, a2, a3, a4) := q
        a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
        line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
        line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
        line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ)

/-- Open core: with no five collinear points, the rich 4-stars of four-point lines have
vanishing density `o(|S|⁵)`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter (fun q : ℝ² × ℝ² × ℝ² × ℝ² × ℝ² =>
      let (b, a1, a2, a3, a4) := q
      a1 ≠ b ∧ a2 ≠ b ∧ a3 ≠ b ∧ a4 ≠ b ∧
      line[ℝ, a1, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a2, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a3, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a4, b] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, a1, b] ≠ line[ℝ, a2, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a1, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a3, b] ∧
      line[ℝ, a2, b] ≠ line[ℝ, a4, b] ∧
      line[ℝ, a3, b] ≠ line[ℝ, a4, b])).card : ℝ) < c * (S.card : ℝ) ^ 5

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

end OMA.R_Erdos101_erdos_101_R17
