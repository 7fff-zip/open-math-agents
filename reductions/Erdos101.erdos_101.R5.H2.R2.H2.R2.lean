import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2

/-!
We localize four-point lines by the irreducible components containing their
points. The rigidity input concerns only triples, as in Theorem 4.1 of
Elekes and Szabó, On Triple Lines and Cubic Curves.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2

open EuclideanGeometry MvPolynomial
open scoped Classical
open OMA.R_Erdos101_erdos_101_R5 (four_lines_finite line_through line_mem_four_of_subset)
open OMA.R_Erdos101_erdos_101_R5_H2_R2 (four_lines_le_three_of_deg_le_three)

/-- At most 4d points lie on linear factors. Charge their lines to a point
and a second point of S. On the remaining lines, choose an irreducible
factor for each of the four points and take the largest class. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (F : MvPolynomial (Fin 2) ℝ) (d : ℕ),
    NonCollinearFor 5 (S : Set ℝ²) → F ≠ 0 → F.totalDegree ≤ d →
    (∀ p ∈ S, eval (fun i => p i) F = 0) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ B ⊆ A, A.card ≤ 4 * d * S.card + d ^ 4 * B.card ∧
        (B.Nonempty → ∃ G : Fin 4 → MvPolynomial (Fin 2) ℝ,
          (∀ j, Irreducible (G j) ∧ G j ∣ F ∧ 2 ≤ (G j).totalDegree) ∧
          ∀ L ∈ B, ∃ e : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)),
            ∀ j, eval (fun i => (e j).val i) (G j) = 0)

/-- Triple-line rigidity on three nonlinear irreducible components.
Quadratically many distinct transversal triple lines force the components
onto one cubic. Nonlinear irreducibles on that cubic must be associates. -/
def H2 : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ N : ℕ,
    ∀ S : Finset ℝ², N ≤ S.card →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible F → Irreducible G → Irreducible H →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ B.card →
        (∀ L ∈ B, ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
          x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ line[ℝ, x, y] = L ∧ z ∈ L ∧
          eval (fun i => x i) F = 0 ∧ eval (fun i => y i) G = 0 ∧
          eval (fun i => z i) H = 0) →
        Associated F G ∧ Associated F H ∧ F.totalDegree ≤ 3

/-- Use slots 0 and 1 twice, first with slot 2 and then with slot 3.
All four marked points on every line then lie on a single cubic. -/
lemma localized_bound (h₂ : H2) (d : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (S : Finset ℝ²), N ≤ S.card →
      ∀ (B : Finset (AffineSubspace ℝ ℝ²)) (G : Fin 4 → MvPolynomial (Fin 2) ℝ),
        (∀ j, Irreducible (G j) ∧ 2 ≤ (G j).totalDegree ∧ (G j).totalDegree ≤ d) →
        (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ L ∈ B, ∃ e : Fin 4 ≃ ↥(S.filter (fun p => p ∈ L)),
          ∀ j, eval (fun i => (e j).val i) (G j) = 0) →
        δ * (S.card : ℝ) ^ 2 ≤ B.card → B.card ≤ 3 := by
  obtain ⟨N, hN⟩ := h₂ d δ hδ
  refine ⟨N, ?_⟩
  intro S hS B G hG hB hmark hdense
  have triple (k : Fin 4) (h0 : 0 ≠ k) (h1 : 1 ≠ k) :
      Associated (G 0) (G 1) ∧ Associated (G 0) (G k) ∧ (G 0).totalDegree ≤ 3 := by
    apply hN S hS (G 0) (G 1) (G k) (hG 0).1 (hG 1).1 (hG k).1
      (hG 0).2.1 (hG 1).2.1 (hG k).2.1 (hG 0).2.2 (hG 1).2.2 (hG k).2.2 B hdense
    intro L hL
    obtain ⟨e, he⟩ := hmark L hL
    have hm (j : Fin 4) := Finset.mem_filter.mp (e j).property
    have hinj : Function.Injective (fun j => (e j).val) :=
      Subtype.val_injective.comp e.injective
    exact ⟨_, (hm 0).1, _, (hm 1).1, _, (hm k).1, hinj.ne (by decide : (0 : Fin 4) ≠ 1),
      hinj.ne h0, hinj.ne h1, line_through (hB L hL) (hm 0).2 (hm 1).2
        (hinj.ne (by decide : (0 : Fin 4) ≠ 1)), (hm k).2, he 0, he 1, he k⟩
  obtain ⟨h01, h02, hcubic⟩ := triple 2 (by decide) (by decide)
  obtain ⟨_, h03, _⟩ := triple 3 (by decide) (by decide)
  have hassoc (j : Fin 4) : Associated (G 0) (G j) := by
    fin_cases j
    · exact Associated.refl _
    · exact h01
    · exact h02
    · exact h03
  let T := S.filter (fun p => eval (fun i => p i) (G 0) = 0)
  have hsub : B ⊆ (four_lines_finite T).toFinset := by
    intro L hL
    apply (four_lines_finite T).mem_toFinset.mpr
    apply line_mem_four_of_subset (Finset.filter_subset ..) (hB L hL)
    intro p hp
    obtain ⟨e, he⟩ := hmark L hL
    obtain ⟨j, hj⟩ := e.surjective ⟨p, hp⟩
    have hval : (e j).val = p := congrArg Subtype.val hj
    have hz := he j
    rw [hval] at hz
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,
      ((hassoc j).map (eval (fun i => p i))).eq_zero_iff.mpr hz⟩
  have hcard := Finset.card_le_card hsub
  rw [← Set.ncard_eq_toFinset_card _ (four_lines_finite T)] at hcard
  exact hcard.trans (four_lines_le_three_of_deg_le_three (hG 0).1.ne_zero hcubic
    (fun _ hp => (Finset.mem_filter.mp hp).2))

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2.H2 := by
  intro h₁ h₂ d c hc
  let δ := c / ((d : ℝ) ^ 4 + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := localized_bound h₂ d δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 * (d : ℝ) + 3) / δ)
  refine ⟨max N (max 1 K), ?_⟩
  intro S hS hcap F hF _ hd hzero
  let A := (four_lines_finite S).toFinset
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun _ h => (four_lines_finite S).mem_toFinset.mp h
  obtain ⟨B, hBA, hcount, hpattern⟩ := h₁ S F d hcap hF hd hzero A hA
  have hn : (1 : ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
  have hKn : (K : ℝ) ≤ S.card := by exact_mod_cast (show K ≤ S.card by omega)
  have hscale : 4 * (d : ℝ) + 3 < δ * S.card := by
    calc
      _ < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hKn hδ.le
  have hthree : 3 < δ * (S.card : ℝ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hn (show 0 ≤ δ * S.card by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hsparse : (B.card : ℝ) < δ * (S.card : ℝ) ^ 2 := by
    by_contra! hdense
    have hpos : 0 < B.card := by exact_mod_cast (show (0 : ℝ) < B.card by linarith)
    obtain ⟨G, hG, hmark⟩ := hpattern (Finset.card_pos.mp hpos)
    have hsmall := hN S ((le_max_left ..).trans hS) B G
      (fun j => ⟨(hG j).1, (hG j).2.2,
        (totalDegree_le_of_dvd_of_isDomain (hG j).2.1 hF).trans hd⟩)
      (fun L hL => hA L (hBA hL)) hmark hdense
    have : (B.card : ℝ) ≤ 3 := by exact_mod_cast hsmall
    linarith
  rw [Set.ncard_eq_toFinset_card _ (four_lines_finite S)]
  have herr : 4 * (d : ℝ) * S.card < δ * (S.card : ℝ) ^ 2 := by
    have hlt : 4 * (d : ℝ) < δ * S.card := by linarith
    nlinarith only [mul_lt_mul_of_pos_right hlt (by linarith : (0 : ℝ) < S.card)]
  calc
    (A.card : ℝ) ≤ 4 * (d : ℝ) * S.card + (d : ℝ) ^ 4 * B.card := by exact_mod_cast hcount
    _ < δ * (S.card : ℝ) ^ 2 + (d : ℝ) ^ 4 * (δ * (S.card : ℝ) ^ 2) :=
      add_lt_add_of_lt_of_le herr (mul_le_mul_of_nonneg_left hsparse.le (by positivity))
    _ = c * (S.card : ℝ) ^ 2 := by
      rw [← one_add_mul, add_comm 1, ← mul_assoc]
      congr 1
      dsimp [δ]
      field_simp

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R2
