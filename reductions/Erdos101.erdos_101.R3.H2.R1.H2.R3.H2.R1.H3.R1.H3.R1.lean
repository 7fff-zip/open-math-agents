import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1
import Mathlib

/-! Affine concentration on anchored four-point lines. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R1

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

private theorem affine_image_no_five (V : Finset ℝ²) (h : NonCollinearFor 5 (V : Set ℝ²))
    (f : ℝ² ≃ᵃ[ℝ] ℝ²) : NonCollinearFor 5 (↑(V.image (fun p => f p)) : Set ℝ²) := by
  classical
  intro A hA hfin hcard hcol
  refine (h (f.symm '' A) ?_ (hfin.image _) ((Set.ncard_image_of_injective _ f.symm.injective).trans hcard)) ?_
  · rintro p ⟨q, hq, rfl⟩
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp (hA hq)
    change f z = q at he
    subst q
    rw [AffineEquiv.symm_apply_apply]
    exact Finset.mem_coe.mpr hz
  · rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol ⊢
    obtain ⟨base, dir, hs⟩ := hcol
    refine ⟨f.symm base, f.symm.linear dir, ?_⟩
    rintro p ⟨q, hq, rfl⟩
    obtain ⟨t, ht⟩ := hs q hq
    refine ⟨t, ?_⟩
    calc
      f.symm q = f.symm (t • dir +ᵥ base) := congrArg f.symm ht
      _ = _ := by rw [AffineEquiv.map_vadd, map_smul]


/-- Two planar sets in which no five points are collinear have uniformly subcubic mixed energy. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ X Y : Finset ℝ²,
    N ≤ X.card → Y.card = X.card →
    NonCollinearFor 5 (X : Set ℝ²) → NonCollinearFor 5 (Y : Set ℝ²) →
    (Finset.addEnergy X Y : ℝ) < ε * (X.card : ℝ)^3

/-- The open inverse step: find one pair of affine maps explaining a positive fraction of the
ordered colored pairs on the anchored four-point lines. The maps may depend on the configuration. -/
def H2 : Prop :=
  ∀ K : ℕ, ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ V B : Finset ℝ²,
    N ≤ V.card → Disjoint V B → NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card^2 ≤ K * V.card →
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (V.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2) →
    (∀ p ∈ V, ∃ a ∈ B, ∃ b ∈ B, ∃ u ∈ B, ∃ v ∈ B,
      a ≠ b ∧ a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ u ≠ v ∧
      line[ℝ,a,b] ≠ line[ℝ,u,v] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,u,v]) →
    ∀ V0 V1 V2 V3 : Finset ℝ², V0 ⊆ V ∧ V1 ⊆ V ∧ V2 ⊆ V ∧ V3 ⊆ V →
    Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 →
    η*(V.card:ℝ) ≤ V0.card → η*(V.card:ℝ) ≤ V1.card →
    η*(V.card:ℝ) ≤ V2.card → η*(V.card:ℝ) ≤ V3.card →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), η*(V.card:ℝ)^2 ≤ A.card →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧ (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧ (V3.filter (fun p => p ∈ L)).card = 1) →
    (∀ L ∈ A, ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0 ∧ p 1 ≠ q 1) →
    (∀ p ∈ V0, η*(V.card:ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
    ∃ f g : ℝ² ≃ᵃ[ℝ] ℝ²,
      let X := V.image (fun p => f p)
      let Y := V.image (fun p => g p)
      c*(V.card:ℝ)^2 ≤ ((X.product Y).filter (fun e =>
        f.symm e.1 ∈ V0 ∧ g.symm e.2 ∈ V1 ∧ e.1+e.2 ∈ V2 ∧
        ∃ L ∈ A, f.symm e.1 ∈ L ∧ g.symm e.2 ∈ L ∧ e.1+e.2 ∈ L)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1.H3 := by
  classical
  intro energy inverse _ _ K η hη
  obtain ⟨c, hc, N, hInv⟩ := inverse K η hη
  obtain ⟨M, hE⟩ := energy (c^2) (sq_pos_of_pos hc)
  refine ⟨max 1 (max N M), ?_⟩
  intro V B hn hdis hno hB hsec hwit V0 V1 V2 V3 hsub hsep d0 d1 d2 d3 A hA hrich hcoord hstar
  have hnN : N ≤ V.card := (le_trans (le_max_left N M) (le_max_right 1 (max N M))).trans hn
  have hnM : M ≤ V.card := (le_trans (le_max_right N M) (le_max_right 1 (max N M))).trans hn
  have hn1 : 1 ≤ V.card := (le_max_left 1 (max N M)).trans hn
  have hnpos : (0:ℝ) < V.card := by exact_mod_cast (show 0 < V.card by omega)
  obtain ⟨f, g, hmany⟩ := hInv V B hnN hdis hno hB hsec hwit V0 V1 V2 V3 hsub hsep d0 d1 d2 d3 A hA hrich hcoord hstar
  let X := V.image (fun p => f p)
  let Y := V.image (fun p => g p)
  let good := (X.product Y).filter (fun e => f.symm e.1 ∈ V0 ∧ g.symm e.2 ∈ V1 ∧
    e.1 + e.2 ∈ V2 ∧ ∃ L ∈ A, f.symm e.1 ∈ L ∧ g.symm e.2 ∈ L ∧ e.1 + e.2 ∈ L)
  let sums := (X.product Y).filter (fun e => e.1 + e.2 ∈ V)
  change c * (V.card : ℝ)^2 ≤ (good.card : ℝ) at hmany
  have hsmall : good ⊆ sums := by
    intro e he
    obtain ⟨hp, _, _, hz, _⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨hp, hsub.2.2.1 hz⟩
  have hle : (good.card : ℝ) ≤ sums.card := by exact_mod_cast Finset.card_le_card hsmall
  have hX : X.card = V.card := Finset.card_image_of_injective _ f.injective
  have hY : Y.card = V.card := Finset.card_image_of_injective _ g.injective
  have hV : NonCollinearFor 5 (V : Set ℝ²) := by
    intro D hd
    refine hno D ?_
    intro z hz
    exact Finset.mem_union_left _ (hd hz)
  have he := hE X Y (by simpa only [hX] using hnM) (hY.trans hX.symm)
    (affine_image_no_five V hV f) (affine_image_no_five V hV g)
  rw [hX] at he
  have hcs : (sums.card : ℝ)^2 ≤ (V.card : ℝ) * (Finset.addEnergy X Y : ℝ) := by
    exact_mod_cast Finset.card_sq_le_card_mul_addEnergy X Y V
  have hlo := pow_le_pow_left₀ (by positivity : 0 ≤ c * (V.card : ℝ)^2) (hmany.trans hle) 2
  have hlt : (c * (V.card : ℝ)^2)^2 < (c * (V.card : ℝ)^2)^2 := calc
    _ ≤ (sums.card : ℝ)^2 := hlo
    _ ≤ (V.card : ℝ) * (Finset.addEnergy X Y : ℝ) := hcs
    _ < (V.card : ℝ) * (c^2 * (V.card : ℝ)^3) := mul_lt_mul_of_pos_left he hnpos
    _ = _ := by ring
  exact (lt_irrefl _ hlt)

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R1_H3_R1
