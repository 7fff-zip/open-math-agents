import OMAReductions.R_Erdos101_erdos_101_R5_H2_R1_H2_R1

/-! If at least η n points each lie on at least η n four-point lines,
counting incidences gives at least η² n² / 4 distinct lines. The first
hypothesis extracts a positive fraction whose four points occupy the same
four ordered classes. Each extracted line is then determined both by its
leftmost pair and by its rightmost pair, so the second hypothesis applies. -/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R5
open scoped Classical Finset

/-- Ordered extraction for a linear four-uniform incidence system. To obtain the
four classes, partition the labels into consecutive bins of roughly equal size.
Blocks repeating a bin are charged to a pair in that bin, and each pair is
charged at most once. Pigeonholing the remaining blocks fixes four distinct bins. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ,
    ∀ {α ι : Type} (U : Finset α) (E : Finset ι) (x : α → ℝ) (R : ι → α → Prop),
      N ≤ U.card → δ * (U.card : ℝ) ^ 2 ≤ E.card →
      (∀ t : ℝ, (U.filter (fun p => x p = t)).card ≤ 4) →
      (∀ e ∈ E, (U.filter (R e)).card = 4) →
      (∀ e ∈ E, ∀ f ∈ E, ∀ p ∈ U, ∀ q ∈ U, p ≠ q →
        R e p → R e q → R f p → R f q → e = f) →
      ∃ A B C D : Finset α, A ⊆ U ∧ B ⊆ U ∧ C ⊆ U ∧ D ⊆ U ∧
        (∀ a ∈ A, ∀ b ∈ B, x a < x b) ∧
        (∀ b ∈ B, ∀ c ∈ C, x b < x c) ∧
        (∀ c ∈ C, ∀ d ∈ D, x c < x d) ∧
        ∃ T ⊆ E, γ * (U.card : ℝ) ^ 2 ≤ T.card ∧
          ∀ e ∈ T, (∃ a ∈ A, R e a) ∧ (∃ b ∈ B, R e b) ∧
            (∃ c ∈ C, R e c) ∧ (∃ d ∈ D, R e d)

/-- Common secants of two pairs of horizontally separated point sets.
Each line in the intersection joins a point of the first set to one of the
second and also joins a point of the third set to one of the fourth. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ U A B C D : Finset ℝ²,
    N ≤ U.card → NonCollinearFor 5 (U : Set ℝ²) →
    A ⊆ U → B ⊆ U → C ⊆ U → D ⊆ U →
    (∀ a ∈ A, ∀ b ∈ B, a 0 < b 0) →
    (∀ b ∈ B, ∀ c ∈ C, b 0 < c 0) →
    (∀ c ∈ C, ∀ d ∈ D, c 0 < d 0) →
    ((((A ×ˢ B).image (fun p => line[ℝ, p.1, p.2])) ∩
      ((C ×ˢ D).image (fun p => line[ℝ, p.1, p.2]))).card : ℝ) < ε * (U.card : ℝ) ^ 2

/-- The point-line double count from the sibling reduction R5.H2.R2. -/
lemma quad_lines_of_linear_deg {V W : Finset ℝ²} {η : ℝ} (hη : 0 < η)
    (hWV : W ⊆ V) (hW_sz : η * (V.card : ℝ) ≤ W.card)
    (hdeg : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    (η ^ 2 / 4) * (V.card : ℝ) ^ 2 ≤ ((four_lines_finite V).toFinset).card := by
  let L4 : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite V).toFinset
  have hdouble : (∑ p ∈ W, (L4.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card := by
    simpa [Finset.bipartiteAbove, Finset.bipartiteBelow] using
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := W) (t := L4) (r := fun p L => p ∈ L)
  have hlower : (W.card : ℝ) * (η * (V.card : ℝ)) ≤
      ∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ) := by
    calc
      (W.card : ℝ) * (η * (V.card : ℝ)) = ∑ _p ∈ W, (η * (V.card : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨A, hA_sz, hA⟩ := hdeg p hp
        have hsub : A ⊆ L4.filter (fun L => p ∈ L) := by
          intro L hL
          exact Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr (hA L hL).2, (hA L hL).1⟩
        exact hA_sz.trans (by exact_mod_cast Finset.card_le_card hsub)
  have hupper : ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card ≤ 4 * L4.card := by
    calc
      ∑ L ∈ L4, (W.filter (fun p => p ∈ L)).card ≤ ∑ _L ∈ L4, 4 := by
        refine Finset.sum_le_sum fun L hL => ?_
        have hL4 : L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
          (Set.Finite.mem_toFinset _).mp hL
        have hsub : W.filter (fun p => p ∈ L) ⊆ V.filter (fun p => p ∈ L) :=
          Finset.filter_subset_filter _ hWV
        exact (Finset.card_le_card hsub).trans (four_points hL4).le
      _ = 4 * L4.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hdouble_r : (∑ p ∈ W, ((L4.filter (fun L => p ∈ L)).card : ℝ)) =
      ∑ L ∈ L4, ((W.filter (fun p => p ∈ L)).card : ℝ) := by
    exact_mod_cast hdouble
  have hupper_r : (∑ L ∈ L4, ((W.filter (fun p => p ∈ L)).card : ℝ)) ≤ 4 * (L4.card : ℝ) := by
    exact_mod_cast hupper
  have hsq : η ^ 2 * (V.card : ℝ) ^ 2 ≤ (W.card : ℝ) * (η * (V.card : ℝ)) := by
    have hnonneg : 0 ≤ η * (V.card : ℝ) := by positivity
    calc
      η ^ 2 * (V.card : ℝ) ^ 2 = (η * (V.card : ℝ)) * (η * (V.card : ℝ)) := by ring
      _ ≤ (W.card : ℝ) * (η * (V.card : ℝ)) := mul_le_mul_of_nonneg_right hW_sz hnonneg
  linarith

lemma first_coordinate_cap {U : Finset ℝ²} (hU : NonCollinearFor 5 (U : Set ℝ²)) (t : ℝ) :
    (U.filter (fun p => p 0 = t)).card ≤ 4 := by
  apply OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1.collinear_subset_card_le_four
    (Finset.filter_subset _ U) hU
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨t • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), EuclideanSpace.single 1 (1 : ℝ), ?_⟩
  intro p hp
  have hx := (Finset.mem_filter.mp hp).2
  refine ⟨p 1, ?_⟩
  ext i
  fin_cases i <;> simp [hx]

lemma in_secants {U A B : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hab : ∀ a ∈ A, ∀ b ∈ B, a 0 < b 0)
    (ha : ∃ a ∈ A, a ∈ L) (hb : ∃ b ∈ B, b ∈ L) :
    L ∈ (A ×ˢ B).image (fun p => line[ℝ, p.1, p.2]) := by
  obtain ⟨a, haA, haL⟩ := ha
  obtain ⟨b, hbB, hbL⟩ := hb
  have hne : a ≠ b := fun h => (hab a haA b hbB).ne (congrArg (fun p : ℝ² => p 0) h)
  exact Finset.mem_image.mpr
    ⟨(a, b), Finset.mem_product.mpr ⟨haA, hbB⟩, line_through hL haL hbL hne⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1.H2 := by
  intro extract sparse η hη
  obtain ⟨γ, hγ, N₁, bins⟩ := extract (η ^ 2 / 4) (by positivity)
  obtain ⟨N₂, bound⟩ := sparse γ hγ
  refine ⟨max N₁ N₂, ?_⟩
  intro U W hN hWU hnc X Y Z _ _ _ _ _ _ _ _ _ _ hdeg
  by_contra! hW
  let E := (four_lines_finite U).toFinset
  have rich (L) (hL : L ∈ E) : L ∈ linesWithPointsFor 4 (U : Set ℝ²) :=
    (Set.Finite.mem_toFinset _).mp hL
  obtain ⟨A, B, C, D, hA, hB, hC, hD, hAB, hBC, hCD, T, hTE, hT, meets⟩ :=
    bins U E (fun p => p 0) (fun L p => p ∈ L) ((le_max_left ..).trans hN)
      (quad_lines_of_linear_deg hη hWU hW hdeg) (first_coordinate_cap hnc)
      (fun L hL => four_points (rich L hL))
      (fun L hL M hM p _ q _ hpq hpL hqL hpM hqM =>
        (line_through (rich L hL) hpL hqL hpq).symm.trans
          (line_through (rich M hM) hpM hqM hpq))
  have hsub : T ⊆ ((A ×ˢ B).image (fun p => line[ℝ, p.1, p.2])) ∩
      ((C ×ˢ D).image (fun p => line[ℝ, p.1, p.2])) := by
    intro L hL
    obtain ⟨ha, hb, hc, hd⟩ := meets L hL
    exact Finset.mem_inter.mpr
      ⟨in_secants (rich L (hTE hL)) hAB ha hb, in_secants (rich L (hTE hL)) hCD hc hd⟩
  have hlt := bound U A B C D ((le_max_right ..).trans hN) hnc hA hB hC hD hAB hBC hCD
  exact (not_lt_of_ge hT) (lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hlt)

end OMA.R_Erdos101_erdos_101_R5_H2_R1_H2_R1_H2_R1
