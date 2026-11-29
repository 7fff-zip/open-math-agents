import OMAReductions.R_Erdos101_erdos_101_R37

/-!
A reduction to quadruple crossings with four separated ranges of slopes.
Generic rotation makes all slopes distinct, including within each range.
This preserves the restriction on incidences in the projective direction
as well as the multiplicity bound at finite crossings.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos101_erdos_101_R37_H2_R3

open EuclideanGeometry
open scoped Classical

/- Regard a coefficient pair (a,b) as the graph of x ↦ a*x+b.
After a generic rotation, duality takes primal four-point lines to quadruple
crossings. Partition the coefficients in slope order into K balanced blocks.
Crossings using two slopes in one block cost at most the sum of the numbers
of pairs within blocks. For K large compared with the reciprocal density
this discards at most half the crossings. Pigeonhole the surviving crossings
by their four distinct block indices. -/
def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ρ * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      ∃ F : Fin 4 → Finset (ℝ × ℝ), ∃ V : Finset (ℝ × ℝ),
        (∀ i, (F i).card ≤ S.card) ∧
        (Set.InjOn Prod.fst (↑(Finset.univ.biUnion F) : Set (ℝ × ℝ))) ∧
        (∀ i j, i < j → ∀ p ∈ F i, ∀ q ∈ F j, p.1 < q.1) ∧
        (∀ x y : ℝ,
          (((Finset.univ.biUnion F).filter (fun p => p.1 * x + p.2 = y)).card ≤ 4)) ∧
        (∀ v ∈ V, ∀ i, ∃ p ∈ F i, p.1 * v.1 + p.2 = v.2) ∧
        c * (S.card : ℝ) ^ 2 ≤ V.card

/- Overlay two arrangements, pairing the lowest two slope classes in the
first and the highest two in the second. Bound the common bichromatic
vertices. Each arrangement by itself may have quadratically many vertices. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F : Fin 4 → Finset (ℝ × ℝ), (∀ i, (F i).card ≤ n) →
      Set.InjOn Prod.fst (↑(Finset.univ.biUnion F) : Set (ℝ × ℝ)) →
      (∀ i j, i < j → ∀ p ∈ F i, ∀ q ∈ F j, p.1 < q.1) →
      (∀ x y : ℝ,
        (((Finset.univ.biUnion F).filter (fun p => p.1 * x + p.2 = y)).card ≤ 4)) →
      ∀ V : Finset (ℝ × ℝ),
        (∀ v ∈ V, ∀ i, ∃ p ∈ F i, p.1 * v.1 + p.2 = v.2) →
        (V.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R37.H2 := by
  intro extract overlay Θ hΘ
  refine ⟨Θ / 2, by positivity, ?_⟩
  intro M
  obtain ⟨c, hc, A, hA⟩ := extract (Θ / 2) (by positivity)
  obtain ⟨B, hB⟩ := overlay (c / 2) (by positivity)
  refine ⟨max 1 (max A B), ?_⟩
  intro S hS cap _ deletion _
  have dense := deletion ∅ (Finset.empty_subset S)
  simp only [Finset.card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at dense
  have hρ : Θ / 2 * (S.card : ℝ) ^ 2 ≤
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) := by
    rw [show Θ / 2 = Θ - Θ / 2 by ring]
    linarith only [dense, Nat.cast_nonneg
      ((linesWithPointsFor 4 ((∅ : Finset ℝ²) : Set ℝ²)).ncard) (α := ℝ)]
  obtain ⟨F, V, sizes, distinct, slopes, mult, hits, lower⟩ :=
    hA S (by omega) cap hρ
  have upper := hB S.card (by omega) F sizes distinct slopes mult V hits
  have hn : 0 < S.card := by omega
  have hsq : 0 < (S.card : ℝ) ^ 2 := by positivity
  linarith [mul_pos hc hsq]

end OMA.R_Erdos101_erdos_101_R37_H2_R3
