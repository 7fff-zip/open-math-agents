import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3
import Mathlib

/-! Dense pairs on four-point lines give many logarithmic root sets carrying
a simultaneous radial transversal. The triangle-removal argument follows
@Masselorc's registered reduction in PR 40754. The triangle-degree
Cauchy–Schwarz bound follows @DPS0340's registered proof in PR 46201.
The normalized count of unordered roots and the simultaneous greedy thinning
come from our growing-root extraction. The logarithmic budget below holds
uniformly at every fixed scale above the density-dependent threshold. -/

open EuclideanGeometry
open scoped Classical
namespace ConverseTriangles
private lemma eq_of_mem_line_of_ne {a b x y : ℝ²}
    (hx : x ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hy : y ∈ affineSpan ℝ ({a, b} : Set ℝ²))
    (hxy : x ≠ y) :
    affineSpan ℝ ({x, y} : Set ℝ²) = affineSpan ℝ ({a, b} : Set ℝ²) := by
  apply le_antisymm
  · refine affineSpan_le.mpr ?_
    intro p hp
    rcases hp with rfl | rfl
    · exact hx
    · exact hy
  · obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    obtain ⟨v, hv⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hy
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at hu hv
    have huv : v - u ≠ 0 := by
      intro h0
      have heq : u = v := by linarith
      apply hxy
      rw [← hu, ← hv, heq]
    have hyx : y - x = (v - u) • (b - a) := by
      rw [← hv, ← hu, sub_smul]
      abel
    have hba : (v - u)⁻¹ • (y - x) = b - a := by
      rw [hyx, smul_smul, inv_mul_cancel₀ huv, one_smul]
    refine affineSpan_le.mpr ?_
    intro p hp
    rcases hp with rfl | rfl
    · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-u * (v - u)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hba, ← hu, neg_smul]
      abel
    · refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(1 - u) * (v - u)⁻¹, ?_⟩
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hba, ← hu, sub_smul, one_smul]
      abel

private lemma collinear_mem_affineSpan_of_ne {x y z : ℝ²}
    (hcol : Collinear ℝ ({x, y, z} : Set ℝ²)) (hxy : x ≠ y) :
    z ∈ affineSpan ℝ ({x, y} : Set ℝ²) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp hcol
  obtain ⟨rx, hrx⟩ := hv x (by simp)
  obtain ⟨ry, hry⟩ := hv y (by simp)
  obtain ⟨rz, hrz⟩ := hv z (by simp)
  rw [vadd_eq_add] at hrx hry hrz
  have hryx : ry - rx ≠ 0 := by
    intro h0
    have heq : rx = ry := by linarith
    apply hxy
    rw [hrx, hry, heq]
  have hyx : y - x = (ry - rx) • v := by
    rw [hrx, hry, sub_smul]
    abel
  have hv_eq : (ry - rx)⁻¹ • (y - x) = v := by
    rw [hyx, smul_smul, inv_mul_cancel₀ hryx, one_smul]
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(rz - rx) * (ry - rx)⁻¹, ?_⟩
  rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, mul_smul, hv_eq, hrx, hrz, sub_smul]
  abel

theorem noncollinear_triangles_of_four_point_lines
    (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)) (ε : ℝ)
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hbig : ε * (T.card : ℝ) ^ 2 ≤ (F.card : ℝ)) :
    SimpleGraph.triangleRemovalBound ε * (T.card : ℝ) ^ 3 - 4 * (F.card : ℝ) ≤
      (((T.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → affineSpan ℝ ({x, y} : Set ℝ²) ∈ F)).card : ℝ) := by
  classical
  have hL_span : ∀ L ∈ F, ∃ a b : ℝ², affineSpan ℝ ({a, b} : Set ℝ²) = L := by
    intro L hL
    have hL' := hF L hL
    dsimp only [linesWithPointsFor] at hL'
    rcases hL'.1 with ⟨a, _, b, _, _, hEq⟩
    exact ⟨a, b, hEq⟩
  have hL_eq : ∀ L ∈ F, ∀ x y : ℝ², x ∈ L → y ∈ L → x ≠ y →
      affineSpan ℝ ({x, y} : Set ℝ²) = L := by
    intro L hL x y hx hy hxy
    obtain ⟨a, b, rfl⟩ := hL_span L hL
    exact eq_of_mem_line_of_ne hx hy hxy
  have hcard_sub : ∀ L ∈ F, (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).card = 4 := by
    intro L hL
    have hL' := hF L hL
    dsimp only [linesWithPointsFor] at hL'
    have hncard : ((L : Set ℝ²) ∩ (T : Set ℝ²)).ncard = 4 := hL'.2
    have hfilt : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [and_comm]
    have hcardT : (T.filter (fun p => p ∈ L)).card = 4 := by
      rw [← Set.ncard_coe_finset, hfilt, hncard]
    have himg : (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).image Subtype.val =
        T.filter (fun p => p ∈ L) := by
      ext p
      simp
      tauto
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, hcardT]
  let G : SimpleGraph ↥T :=
    { Adj := fun u v => u ≠ v ∧ ∃ L ∈ F, (u : ℝ²) ∈ L ∧ (v : ℝ²) ∈ L
      symm := ⟨fun _ _ ⟨hne, L, hL, hu, hv⟩ => ⟨hne.symm, L, hL, hv, hu⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hex_tri : ∀ L : AffineSubspace ℝ ℝ², L ∈ F →
      ∃ t : Finset ↥T, t ⊆ Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L) ∧ t.card = 3 := by
    intro L hL
    exact Finset.exists_subset_card_eq (by rw [hcard_sub L hL]; decide)
  let tri : AffineSubspace ℝ ℝ² → Finset ↥T :=
    fun L => if hL : L ∈ F then (hex_tri L hL).choose else ∅
  have htri_sub : ∀ L ∈ F, tri L ⊆ Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L) := by
    intro L hL
    dsimp only [tri]
    rw [dif_pos hL]
    exact (hex_tri L hL).choose_spec.1
  have htri_card : ∀ L ∈ F, (tri L).card = 3 := by
    intro L hL
    dsimp only [tri]
    rw [dif_pos hL]
    exact (hex_tri L hL).choose_spec.2
  have htri_inj : Set.InjOn tri (F : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ hEq
    have hcard1 : 1 < (tri L₁).card := by rw [htri_card L₁ hL₁]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard1
    have hu1 : (u : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hu)).2
    have hv1 : (v : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hv)).2
    have hu2 : (u : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ (hEq ▸ hu))).2
    have hv2 : (v : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ (hEq ▸ hv))).2
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    exact (hL_eq L₁ hL₁ _ _ hu1 hv1 hne).symm.trans (hL_eq L₂ hL₂ _ _ hu2 hv2 hne)
  let tris : Finset (Finset ↥T) := F.image tri
  have htris_sub : tris ⊆ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
    rw [SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨?_, htri_card L hL⟩
    intro u hu v hv huv
    exact ⟨huv, L, hL,
      (Finset.mem_filter.mp (htri_sub L hL hu)).2,
      (Finset.mem_filter.mp (htri_sub L hL hv)).2⟩
  have htris_pd : (tris : Set (Finset ↥T)).Pairwise
      (fun x y => ((x : Set ↥T) ∩ (y : Set ↥T)).Subsingleton) := by
    intro x hx y hy hxy
    obtain ⟨L₁, hL₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    have hLne : L₁ ≠ L₂ := fun h => hxy (congrArg tri h)
    intro u hu v hv
    by_contra huv
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    have hu1 : (u : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hu.1)).2
    have hv1 : (v : ℝ²) ∈ L₁ := (Finset.mem_filter.mp (htri_sub L₁ hL₁ hv.1)).2
    have hu2 : (u : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ hu.2)).2
    have hv2 : (v : ℝ²) ∈ L₂ := (Finset.mem_filter.mp (htri_sub L₂ hL₂ hv.2)).2
    exact hLne ((hL_eq L₁ hL₁ _ _ hu1 hv1 hne).symm.trans (hL_eq L₂ hL₂ _ _ hu2 hv2 hne))
  have htris_card : tris.card = F.card := Finset.card_image_of_injOn htri_inj
  have htris_big : ε * ((Fintype.card ↥T ^ 2 : ℕ) : ℝ) ≤ (tris.card : ℝ) := by
    rw [htris_card, Fintype.card_coe, Nat.cast_pow]
    exact hbig
  have hfar : G.FarFromTriangleFree ε :=
    SimpleGraph.farFromTriangleFree_of_disjoint_triangles tris htris_sub htris_pd htris_big
  have hcliques : SimpleGraph.triangleRemovalBound ε * (Fintype.card ↥T : ℝ) ^ 3 ≤
      ((G.cliqueFinset 3).card : ℝ) := hfar.le_card_cliqueFinset
  rw [Fintype.card_coe] at hcliques
  let colCliques : Finset (Finset ↥T) :=
    (G.cliqueFinset 3).filter (fun t => Collinear ℝ (Subtype.val '' (t : Set ↥T)))
  let propCliques : Finset (Finset ↥T) :=
    (G.cliqueFinset 3).filter (fun t => ¬ Collinear ℝ (Subtype.val '' (t : Set ↥T)))
  have hsplit : (G.cliqueFinset 3).card = colCliques.card + propCliques.card := by
    have hunion : G.cliqueFinset 3 = colCliques ∪ propCliques := by
      ext t
      simp only [Finset.mem_union, Finset.mem_filter, colCliques, propCliques]
      tauto
    have hdisj : Disjoint colCliques propCliques :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcol_sub : colCliques ⊆
      F.biUnion (fun L => (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3) := by
    intro t ht
    have ht_clq : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
    have ht_col : Collinear ℝ (Subtype.val '' (t : Set ↥T)) := (Finset.mem_filter.mp ht).2
    have hcard1 : 1 < t.card := by rw [ht_clq.2]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hcard1
    have hadj : G.Adj u v := ht_clq.1 hu hv huv
    obtain ⟨_, L, hL, huL, hvL⟩ := hadj
    have hne : (u : ℝ²) ≠ (v : ℝ²) := Subtype.coe_ne_coe.mpr huv
    have hL_uv : affineSpan ℝ ({(u : ℝ²), (v : ℝ²)} : Set ℝ²) = L := hL_eq L hL _ _ huL hvL hne
    refine Finset.mem_biUnion.mpr ⟨L, hL, Finset.mem_powersetCard.mpr ⟨?_, ht_clq.2⟩⟩
    intro w hw
    have hcol3 : Collinear ℝ ({(u : ℝ²), (v : ℝ²), (w : ℝ²)} : Set ℝ²) := by
      obtain ⟨p₀, dir, hdir⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp ht_col
      refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨p₀, dir, ?_⟩
      intro p hp
      rcases hp with rfl | rfl | rfl
      · exact hdir _ ⟨u, hu, rfl⟩
      · exact hdir _ ⟨v, hv, rfl⟩
      · exact hdir _ ⟨w, hw, rfl⟩
    have hwL : (w : ℝ²) ∈ L := by
      rw [← hL_uv]
      exact collinear_mem_affineSpan_of_ne hcol3 hne
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwL⟩
  have hcol_le : colCliques.card ≤ 4 * F.card := by
    calc colCliques.card
        ≤ (F.biUnion (fun L => (Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3)).card :=
          Finset.card_le_card hcol_sub
      _ ≤ ∑ L ∈ F, ((Finset.univ.filter (fun u : ↥T => (u : ℝ²) ∈ L)).powersetCard 3).card :=
          Finset.card_biUnion_le
      _ = ∑ _L ∈ F, 4 := by
          refine Finset.sum_congr rfl fun L hL => ?_
          rw [Finset.card_powersetCard, hcard_sub L hL]
          norm_num
      _ = 4 * F.card := by simp [mul_comm]
  let out : Finset (Finset ℝ²) :=
    (T.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → affineSpan ℝ ({x, y} : Set ℝ²) ∈ F)
  let lift : Finset ↥T → Finset ℝ² := fun t => t.image Subtype.val
  have hlift_inj : Function.Injective lift := by
    intro t₁ t₂ hEq
    ext u
    have hmem : (u : ℝ²) ∈ lift t₁ ↔ (u : ℝ²) ∈ lift t₂ := by rw [hEq]
    simpa [lift] using hmem
  have hprop_sub : propCliques.image lift ⊆ out := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have ht_clq : G.IsNClique 3 t := SimpleGraph.mem_cliqueFinset_iff.mp (Finset.mem_filter.mp ht).1
    have ht_ncol : ¬ Collinear ℝ (Subtype.val '' (t : Set ↥T)) := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p hp
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hp
      exact u.2
    · rw [Finset.card_image_of_injective _ Subtype.val_injective, ht_clq.2]
    · simpa [lift, Finset.coe_image] using ht_ncol
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      have huv : u ≠ v := fun h => hxy (congrArg Subtype.val h)
      obtain ⟨_, L, hL, huL, hvL⟩ := ht_clq.1 hu hv huv
      rw [hL_eq L hL _ _ huL hvL hxy]
      exact hL
  have hprop_le : propCliques.card ≤ out.card := by
    rw [← Finset.card_image_of_injective propCliques hlift_inj]
    exact Finset.card_le_card hprop_sub
  have hsplitR : ((G.cliqueFinset 3).card : ℝ) = (colCliques.card : ℝ) + (propCliques.card : ℝ) := by
    exact_mod_cast hsplit
  have hcolR : (colCliques.card : ℝ) ≤ 4 * (F.card : ℝ) := by exact_mod_cast hcol_le
  have hpropR : (propCliques.card : ℝ) ≤ (out.card : ℝ) := by exact_mod_cast hprop_le
  change SimpleGraph.triangleRemovalBound ε * (T.card : ℝ) ^ 3 - 4 * (F.card : ℝ) ≤ (out.card : ℝ)
  linarith



end ConverseTriangles

namespace SiblingTriangleMomentHelpers

open EuclideanGeometry Finset
open scoped BigOperators Classical

private lemma sum_deg_eq_three_mul_card {U : Finset ℝ²} {Δ : Finset (Finset ℝ²)}
    (hsub : Δ ⊆ U.powersetCard 3) :
    ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card = 3 * Δ.card := by
  have h1 : ∀ v ∈ U, (Δ.filter (fun s => v ∈ s)).card =
      ∑ s ∈ Δ, if v ∈ s then 1 else 0 := fun v _ => Finset.card_filter _ _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ s ∈ Δ, (∑ v ∈ U, if v ∈ s then 1 else 0) = 3 := by
    intro s hs
    have hsU := Finset.mem_powersetCard.mp (hsub hs)
    rw [← Finset.card_filter]
    have heq : U.filter (fun v => v ∈ s) = s := by
      ext v
      simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv => hsU.1 hv
    rw [heq, hsU.2]
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]

theorem h2_triangle_cs :
    ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)),
      Δ ⊆ U.powersetCard 3 →
      9 * Δ.card ^ 2 ≤ U.card * ∑ v ∈ U, (Δ.filter (fun s => v ∈ s)).card ^ 2 := by
  intro U Δ hsub
  have hsum_nat := sum_deg_eq_three_mul_card hsub
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1 : ℝ))
    (fun v => ((Δ.filter (fun s => v ∈ s)).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum : ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) = 3 * (Δ.card : ℝ) := by
    exact_mod_cast hsum_nat
  rw [hsum] at hcs
  have hreal : (9 * Δ.card ^ 2 : ℝ) ≤
      (U.card : ℝ) * ∑ v ∈ U, ((Δ.filter (fun s => v ∈ s)).card : ℝ) ^ 2 := by
    linarith
  exact_mod_cast hreal

end SiblingTriangleMomentHelpers

namespace PairEnergy
open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem extract_carriers {T : Finset ℝ²} {E : Finset (Finset ℝ²)}
    (hE : E ⊆ T.powersetCard 2)
    (hsupport : ∀ e ∈ E, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4) :
    ∃ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
      E.card ≤ 6 * F.card ∧ F.card ≤ T.card ^ 2 := by
  classical
  let carrier (e : Finset ℝ²) := affineSpan ℝ (e : Set ℝ²)
  let F := E.image carrier
  let support (L : AffineSubspace ℝ ℝ²) := T.filter fun z => z ∈ L
  have hs (L) (hL : L ∈ F) : (support L).card = 4 := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hL
    exact hsupport e he
  refine ⟨F, ?_, ?_, ?_⟩
  · intro L hL
    obtain ⟨e, he, rfl⟩ := mem_image.mp hL
    obtain ⟨hsub, htwo⟩ := mem_powersetCard.mp (hE he)
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp htwo
    refine ⟨⟨x, hsub (by simp), y, hsub (by simp), hxy, ?_⟩, ?_⟩
    · simp [carrier]
    · have hset : (↑(support (carrier {x,y})) : Set ℝ²) =
          (↑(carrier {x,y}) : Set ℝ²) ∩ (T : Set ℝ²) := by
        ext p
        simp [support, and_comm]
      rw [← hset, Set.ncard_coe_finset]
      exact hsupport _ he
  · have hcov : E ⊆ F.biUnion (fun L => (support L).powersetCard 2) := by
      intro e he
      obtain ⟨hsub,htwo⟩ := mem_powersetCard.mp (hE he)
      exact mem_biUnion.mpr ⟨carrier e,mem_image_of_mem _ he,mem_powersetCard.mpr
        ⟨fun x hx => mem_filter.mpr ⟨hsub hx,subset_affineSpan ℝ _ hx⟩,htwo⟩⟩
    calc
      E.card ≤ (F.biUnion (fun L => (support L).powersetCard 2)).card := card_le_card hcov
      _ ≤ ∑ L ∈ F, ((support L).powersetCard 2).card := card_biUnion_le
      _ = ∑ _L ∈ F, 6 := by
        apply sum_congr rfl
        intro L hL
        rw [card_powersetCard, hs L hL]
        decide
      _ = 6 * F.card := by simp [mul_comm]
  · calc
      F.card ≤ E.card := card_image_le
      _ ≤ (T.powersetCard 2).card := card_le_card hE
      _ ≤ T.card ^ 2 := by rw [card_powersetCard]; exact Nat.choose_le_pow _ _

theorem dense_pairs_force_energy :
    ∀ s : ℕ, 0 < s → ∃ c : ℕ, 0 < c ∧ ∃ N : ℕ,
      ∀ T : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      ∀ E ⊆ T.powersetCard 2,
        (∀ e ∈ E, (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4) →
        T.card^2 ≤ s * E.card →
        ∃ D ⊆ T.powersetCard 3,
          (∀ e ∈ D, ¬ Collinear ℝ (e : Set ℝ²) ∧
            ∀ x ∈ e, ∀ y ∈ e, x ≠ y → line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
          9 * T.card^5 ≤ c^2 * ∑ v ∈ T, (D.filter (v ∈ ·)).card^2 := by
  intro s hs
  let ε := 1 / (6 * (s : ℝ))
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hε : 0 < ε := by dsimp [ε]; positivity
  let δ := SimpleGraph.triangleRemovalBound ε
  have hδ : 0 < δ := SimpleGraph.triangleRemovalBound_pos hε
  obtain ⟨c,hc'⟩ := exists_nat_gt (2 / δ)
  have hcR : 0 < (c : ℝ) := (div_pos (by norm_num) hδ).trans hc'
  have hc : 0 < c := by exact_mod_cast hcR
  have h2 : 2 < (c : ℝ)*δ := (div_lt_iff₀ hδ).mp hc'
  refine ⟨c, hc, 4*c+1, ?_⟩
  intro T hn _hcap E hE hsupport hmass
  obtain ⟨F,hF,hEF,hFT⟩ := extract_carriers hE hsupport
  have hdense : T.card^2 ≤ (6*s)*F.card := by
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using
      hmass.trans (Nat.mul_le_mul_left s hEF)
  have hdenseR : (T.card:ℝ)^2 ≤ (6*(s:ℝ))*(F.card:ℝ) := by exact_mod_cast hdense
  have hbig : ε*(T.card:ℝ)^2 ≤ F.card := by
    dsimp [ε]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 6*(s:ℝ)), mul_comm]
    exact hdenseR
  let D := (T.powersetCard 3).filter (fun e : Finset ℝ² => ¬ Collinear ℝ (e:Set ℝ²) ∧
    ∀ x ∈ e, ∀ y ∈ e, x ≠ y → line[ℝ,x,y] ∈ F)
  have htri : δ*(T.card:ℝ)^3 - 4*(F.card:ℝ) ≤ D.card :=
    ConverseTriangles.noncollinear_triangles_of_four_point_lines T F ε hF hbig
  have hsub : D ⊆ T.powersetCard 3 := filter_subset _ _
  refine ⟨D,hsub,?_,?_⟩
  · intro e he
    obtain ⟨_,hnc,hl⟩ := mem_filter.mp he
    exact ⟨hnc,fun x hx y hy hxy => hF _ (hl x hx y hy hxy)⟩
  · have hFR : (F.card:ℝ) ≤ (T.card:ℝ)^2 := by exact_mod_cast hFT
    have hn' : 4*(c:ℝ) < (T.card:ℝ) := by exact_mod_cast (show 4*c < T.card by omega)
    have hnR : 0 < (T.card:ℝ) := by linarith
    have hp : 4*(c:ℝ)*(F.card:ℝ) ≤ (T.card:ℝ)^3 := calc
      _ ≤ 4*(c:ℝ)*(T.card:ℝ)^2 := mul_le_mul_of_nonneg_left hFR (by positivity)
      _ ≤ (T.card:ℝ)*(T.card:ℝ)^2 := mul_le_mul_of_nonneg_right hn'.le (sq_nonneg _)
      _ = _ := by ring
    have hDmassR : (T.card:ℝ)^3 ≤ (c:ℝ)*D.card := by
      nlinarith only [mul_lt_mul_of_pos_right h2 (pow_pos hnR 3),
        mul_le_mul_of_nonneg_left htri hcR.le,hp]
    have hDmass : T.card^3 ≤ c*D.card := by exact_mod_cast hDmassR
    have hcs := SiblingTriangleMomentHelpers.h2_triangle_cs T D hsub
    apply Nat.le_of_mul_le_mul_left (c := T.card)
    · calc
        T.card*(9*T.card^5) = 9*(T.card^3)^2 := by ring
        _ ≤ 9*(c*D.card)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDmass 2)
        _ = c^2*(9*D.card^2) := by ring
        _ ≤ c^2*(T.card*∑ v ∈ T, (D.filter (v ∈ ·)).card^2) := Nat.mul_le_mul_left _ hcs
        _ = _ := by ring
    · omega

end PairEnergy

namespace SharpThin
open Finset
open scoped Classical BigOperators

variable {α γ : Type*} [DecidableEq α]

/-- The average weighted contribution of one mark cannot decrease after one
vertex is accepted and its closed neighborhood is removed. -/
lemma mark_average (V S : Finset α) (N : α → Finset α) (k d : ℕ)
    (hS : S ⊆ V) (hk : S.card ≤ k) (hdeg : ∀ x ∈ V, (N x).card ≤ d)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, y ∈ N x → x ∈ N y)
    (hind : ∀ x ∈ S, Disjoint S (N x)) :
    V.card * (d+1)^(k-S.card) ≤ ∑ v ∈ V,
      if Disjoint S (N v) then (d+1)^(k-(S.erase v).card) else 0 := by
  classical
  let G := V.filter (fun x => Disjoint S (N x))
  have hSG : S ⊆ G := fun x hx => mem_filter.mpr ⟨hS hx,hind x hx⟩
  have hbad : V \ G ⊆ S.biUnion N := by
    intro v hv
    obtain ⟨hvV,hvG⟩ := mem_sdiff.mp hv
    have hno : ¬Disjoint S (N v) := fun hd => hvG (mem_filter.mpr ⟨hvV,hd⟩)
    obtain ⟨s,hs,hsN⟩ := not_disjoint_iff.mp hno
    exact mem_biUnion.mpr ⟨s,hs,hsym v hvV s (hS hs) hsN⟩
  have hmiss : (V \ G).card ≤ S.card*d := calc
    _ ≤ ∑ s ∈ S, (N s).card := (card_le_card hbad).trans card_biUnion_le
    _ ≤ ∑ _ ∈ S,d := sum_le_sum (fun s hs => hdeg s (hS hs))
    _ = _ := by simp
  let w := (d+1)^(k-S.card)
  have hmass : V.card ≤ (G \ S).card + S.card*(d+1) := by
    have h₁ := card_sdiff_add_card_eq_card (show G ⊆ V from filter_subset _ _)
    have h₂ := card_sdiff_add_card_eq_card hSG
    nlinarith only [h₁,h₂,hmiss]
  have hkeep (s) (hs : s ∈ S) : (d+1)^(k-(S.erase s).card) = (d+1)*w := by
    rw [card_erase_of_mem hs]
    have hspos := card_pos.mpr ⟨s,hs⟩
    rw [show k-(S.card-1) = (k-S.card)+1 by omega,pow_succ']
  rw [← sum_filter]
  change V.card*w ≤ ∑ v ∈ G, (d+1)^(k-(S.erase v).card)
  rw [← sum_sdiff hSG]
  have haway : ∀ v ∈ G \ S, (d+1)^(k-(S.erase v).card)=w := by
    intro v hv
    rw [erase_eq_of_notMem (mem_sdiff.mp hv).2]
  rw [sum_const_nat haway, sum_const_nat hkeep]
  simpa only [Nat.add_mul, mul_assoc] using Nat.mul_le_mul_right w hmass

/-- Choose an independent set whose retained marks dominate their original
weighted mass. Weights depend only on the number of unsupported vertices. -/
theorem select_weighted (N : α → Finset α) (k d : ℕ) (V : Finset α) (D : Finset γ)
    (P : γ → Finset α) (hdeg : ∀ x ∈ V, (N x).card ≤ d)
    (hloop : ∀ x ∈ V, x ∉ N x)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, y ∈ N x → x ∈ N y)
    (hP : ∀ e ∈ D, P e ⊆ V ∧ (P e).card ≤ k ∧ ∀ x ∈ P e, Disjoint (P e) (N x)) :
    ∃ X ⊆ V, (∀ x ∈ X, ∀ y ∈ X, y ∉ N x) ∧
      (∑ e ∈ D, (d+1)^(k-(P e).card)) ≤ (d+1)^k * (D.filter (fun e => P e ⊆ X)).card := by
  classical
  induction V using Finset.strongInductionOn generalizing D P with
  | _ V ih =>
    by_cases hvne : V.Nonempty
    · let mass := ∑ e ∈ D, (d+1)^(k-(P e).card)
      let step := fun (v : α) (e : γ) => if Disjoint (P e) (N v) then (d+1)^(k-((P e).erase v).card) else 0
      have havg : (∑ _ ∈ V,mass) ≤ ∑ v ∈ V, ∑ e ∈ D, step v e := calc
        _ = ∑ e ∈ D, V.card*(d+1)^(k-(P e).card) := by simp [mass,mul_sum]
        _ ≤ ∑ e ∈ D, ∑ v ∈ V, step v e := sum_le_sum (fun e he =>
          mark_average V (P e) N k d (hP e he).1 (hP e he).2.1 hdeg hsym (hP e he).2.2)
        _ = _ := sum_comm
      obtain ⟨v,hv,hretain⟩ := exists_le_of_sum_le hvne havg
      let V' := V.erase v \ N v
      let D' := D.filter (fun e => Disjoint (P e) (N v))
      let P' := fun e => (P e).erase v
      have hlt : V' ⊂ V := Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset hv)
      have hsubV : V' ⊆ V := Finset.Subset.trans sdiff_subset (erase_subset _ _)
      have hP' : ∀ e ∈ D', P' e ⊆ V' ∧ (P' e).card ≤ k ∧ ∀ x ∈ P' e, Disjoint (P' e) (N x) := by
        intro e he
        obtain ⟨heD,hdis⟩ := mem_filter.mp he
        obtain ⟨hPV,hk,hind⟩ := hP e heD
        refine ⟨?_, (card_le_card (erase_subset _ _)).trans hk, ?_⟩
        · intro z hz
          obtain ⟨hne,hmem⟩ := mem_erase.mp hz
          exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne,hPV hmem⟩,disjoint_left.mp hdis hmem⟩
        · intro x hx
          exact (hind x (mem_of_mem_erase hx)).mono_left (erase_subset _ _)
      obtain ⟨X,hXV,hind,hcount⟩ := ih V' hlt D' P'
        (fun x hx => hdeg x (hsubV hx)) (fun x hx => hloop x (hsubV hx))
        (fun x hx y hy => hsym x (hsubV hx) y (hsubV hy)) hP'
      refine ⟨insert v X, insert_subset hv (hXV.trans hsubV), ?_, ?_⟩
      · intro x hx y hy
        rcases mem_insert.mp hx with hxv | hxX
        · subst x
          rcases mem_insert.mp hy with hyv | hyX
          · subst y
            exact hloop _ hv
          · exact (mem_sdiff.mp (hXV hyX)).2
        · rcases mem_insert.mp hy with hyv | hyX
          · subst y
            exact fun h => (mem_sdiff.mp (hXV hxX)).2 (hsym _ (hsubV (hXV hxX)) _ hv h)
          · exact hind _ hxX _ hyX
      · have hsums : (∑ e ∈ D, step v e) = ∑ e ∈ D', (d+1)^(k-(P' e).card) := (sum_filter ..).symm
        have hfinal : D'.filter (fun e => P' e ⊆ X) ⊆ D.filter (fun e => P e ⊆ insert v X) := by
          intro e he
          obtain ⟨heD', heX⟩ := mem_filter.mp he
          refine mem_filter.mpr ⟨(mem_filter.mp heD').1, ?_⟩
          intro z hz
          by_cases hvz : z=v
          · exact mem_insert.mpr (Or.inl hvz)
          · exact mem_insert_of_mem (heX (mem_erase.mpr ⟨hvz,hz⟩))
        exact ((hretain.trans_eq hsums).trans hcount).trans (Nat.mul_le_mul_left _ (card_le_card hfinal))
    · have heq := not_nonempty_iff_eq_empty.mp hvne
      have hzero e (he : e ∈ D) : P e = ∅ := by
        apply subset_empty.mp
        exact heq ▸ (hP e he).1
      refine ⟨∅,empty_subset _,by simp,?_⟩
      rw [filter_eq_self.mpr (fun e he => by simp [hzero e he])]
      rw [sum_const_nat (m := (d+1)^k) (fun e he => by simp [hzero e he]),mul_comm]

/-- For bounded-degree conflicts, at least one entire independent set
contains a (d+1)^(-k) share of the marked independent supports. -/
theorem select (N : α → Finset α) (k d : ℕ) (V : Finset α) (D : Finset γ)
    (P : γ → Finset α) (hdeg : ∀ x ∈ V, (N x).card ≤ d)
    (hloop : ∀ x ∈ V, x ∉ N x)
    (hsym : ∀ x ∈ V, ∀ y ∈ V, y ∈ N x → x ∈ N y)
    (hP : ∀ e ∈ D, P e ⊆ V ∧ (P e).card ≤ k ∧ ∀ x ∈ P e, Disjoint (P e) (N x)) :
    ∃ X ⊆ V, (∀ x ∈ X, ∀ y ∈ X, y ∉ N x) ∧
      D.card ≤ (d+1)^k * (D.filter (fun e => P e ⊆ X)).card := by
  obtain ⟨X,hX,hind,hcount⟩ := select_weighted N k d V D P hdeg hloop hsym hP
  refine ⟨X,hX,hind,le_trans ?_ hcount⟩
  calc
    D.card = ∑ _ ∈ D, 1 := by simp
    _ ≤ _ := sum_le_sum (fun e _ => pow_pos (by omega : 0 < d+1) (k-(P e).card))

end SharpThin


namespace PencilGeometry
open EuclideanGeometry Finset
open scoped Classical
theorem pencil_line_bound (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²)) (v b : ℝ²) :
    (T.filter (fun p => p ∈ line[ℝ, v, b])).card ≤ 4 := by
  by_contra! h
  obtain ⟨S, hs, hfive⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
  apply cap (S : Set ℝ²) (coe_subset.mpr (hs.trans (filter_subset ..)))
    S.finite_toSet (by simpa using hfive)
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨v, b -ᵥ v, ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (mem_filter.mp (hs hp)).2
  exact ⟨u, hu.symm⟩

/-- Every fiber of the pencil map on a set avoiding the root has size at most three. -/
theorem pencil_fiber_le_three (T S : Finset ℝ²) (v : ℝ²) (L : AffineSubspace ℝ ℝ²)
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (hv : v ∈ T) (hS : S ⊆ T.erase v) :
    (S.filter (fun x => line[ℝ, v, x] = L)).card ≤ 3 := by
  by_cases hne : (S.filter (fun x => line[ℝ,v,x] = L)).Nonempty
  · obtain ⟨b, hb⟩ := hne
    have hbL := (mem_filter.mp hb).2
    let P := T.filter (fun p => p ∈ line[ℝ,v,b])
    have hvP : v ∈ P := mem_filter.mpr ⟨hv, left_mem_affineSpan_pair ..⟩
    have hsub : S.filter (fun x => line[ℝ,v,x] = L) ⊆ P.erase v := by
      intro x hx
      obtain ⟨hxS, hxL⟩ := mem_filter.mp hx
      obtain ⟨hne, hxT⟩ := mem_erase.mp (hS hxS)
      apply mem_erase.mpr
      refine ⟨hne, mem_filter.mpr ⟨hxT, ?_⟩⟩
      rw [hbL, ← hxL]
      exact right_mem_affineSpan_pair ..
    have hsize := card_le_card hsub
    rw [card_erase_of_mem hvP] at hsize
    have hfour : P.card ≤ 4 := pencil_line_bound T cap v b
    omega
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem radial_injOn_line {v x y : ℝ²} (hv : v ∉ line[ℝ, x, y]) :
    Set.InjOn (fun z : ℝ² => line[ℝ, v, z]) (line[ℝ, x, y] : Set ℝ²) := by
  intro p hp q hq hrad
  by_contra hpq
  have hop := affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hpq
  have hpr : p ∈ line[ℝ,v,p] := right_mem_affineSpan_pair ..
  change line[ℝ,v,p] = line[ℝ,v,q] at hrad
  have hqr : q ∈ line[ℝ,v,p] := by rw [hrad]; exact right_mem_affineSpan_pair ..
  have hsame := affineSpan_pair_eq_of_mem_of_mem_of_ne hpr hqr hpq
  exact hv ((hop.symm.trans hsame) ▸ left_mem_affineSpan_pair ℝ v p)


end PencilGeometry

namespace SimultaneousPencils
open EuclideanGeometry Finset
open scoped Classical BigOperators

noncomputable def neighbors (T R : Finset ℝ²) (x : ℝ²) : Finset ℝ² :=
  R.biUnion fun v => ((T \ R).filter (fun y => line[ℝ,v,y] = line[ℝ,v,x])).erase x

lemma mem_neighbors {T R : Finset ℝ²} {x y : ℝ²} :
    y ∈ neighbors T R x ↔ y ≠ x ∧ y ∈ T \ R ∧ ∃ v ∈ R, line[ℝ,v,y] = line[ℝ,v,x] := by
  simp only [neighbors, mem_biUnion, mem_erase, mem_filter]
  constructor
  · rintro ⟨v,hv,hyx,hy,he⟩
    exact ⟨hyx,hy,v,hv,he⟩
  · rintro ⟨hyx,hy,v,hv,he⟩
    exact ⟨v,hv,hyx,hy,he⟩

lemma symmetric_on {T R : Finset ℝ²} {x y : ℝ²} (hx : x ∈ T \ R) (hy : y ∈ T \ R) :
    y ∈ neighbors T R x ↔ x ∈ neighbors T R y := by
  simp only [mem_neighbors]
  constructor
  · rintro ⟨h,_,v,hv,he⟩
    exact ⟨h.symm,hx,v,hv,he.symm⟩
  · rintro ⟨h,_,v,hv,he⟩
    exact ⟨h.symm,hy,v,hv,he.symm⟩

lemma neighbors_card {T R : Finset ℝ²}
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (hRT : R ⊆ T) {x : ℝ²} (hx : x ∈ T \ R) :
    (neighbors T R x).card ≤ 2 * R.card := by
  let f (v : ℝ²) := (T \ R).filter (fun y => line[ℝ,v,y] = line[ℝ,v,x])
  calc
    (neighbors T R x).card ≤ ∑ v ∈ R, ((f v).erase x).card := card_biUnion_le
    _ ≤ ∑ _v ∈ R, 2 := by
      apply sum_le_sum
      intro v hv
      have hvsub : T \ R ⊆ T.erase v := by
        intro y hy
        exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hy).2 (he ▸ hv), (mem_sdiff.mp hy).1⟩
      have bound : (f v).card ≤ 3 :=
        PencilGeometry.pencil_fiber_le_three T _ _ _ cap (hRT hv) hvsub
      have hxF : x ∈ f v := mem_filter.mpr ⟨hx,rfl⟩
      rw [card_erase_of_mem hxF]
      omega
    _ = 2 * R.card := by simp [Nat.mul_comm]

lemma support_independent {T R e : Finset ℝ²} (htwo : e.card = 2)
    (hoff : ∀ v ∈ R, v ∉ affineSpan ℝ (e : Set ℝ²)) :
    ∀ x ∈ T.filter (fun p => p ∈ affineSpan ℝ (e : Set ℝ²)),
      ∀ y ∈ T.filter (fun p => p ∈ affineSpan ℝ (e : Set ℝ²)), y ∉ neighbors T R x := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp htwo
  intro x hx y hy h
  obtain ⟨hyx,_,v,hv,he⟩ := mem_neighbors.mp h
  have hvL := hoff v hv
  rw [coe_pair] at hvL
  apply hyx
  apply PencilGeometry.radial_injOn_line hvL _ _ he
  · change y ∈ line[ℝ,a,b]
    simpa only [coe_pair] using (mem_filter.mp hy).2
  · change x ∈ line[ℝ,a,b]
    simpa only [coe_pair] using (mem_filter.mp hx).2

lemma direction_injective {T R X : Finset ℝ²} (hX : X ⊆ T \ R)
    (hind : ∀ x ∈ X, ∀ y ∈ X, y ∉ neighbors T R x) :
    ∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²) := by
  intro v hv x hx y hy he
  by_contra h
  exact hind y hy x hx (mem_neighbors.mpr ⟨h,hX hx,v,hv,he⟩)

end SimultaneousPencils


namespace SimultaneousPencils
open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem four_point_thinning (T R : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (hRT : R ⊆ T) (D : Finset (Finset ℝ²))
    (hD : ∀ e ∈ D, e.card = 2 ∧ (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
      ∀ v ∈ R, v ∉ affineSpan ℝ (e : Set ℝ²)) :
    ∃ X ⊆ T \ R, (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) ∧
      D.card ≤ (2*R.card+1)^4 * (D.filter (fun (e : Finset ℝ²) =>
        T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X)).card := by
  let P (e : Finset ℝ²) := T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))
  have hP : ∀ e ∈ D, P e ⊆ T \ R ∧ (P e).card ≤ 4 ∧
      ∀ x ∈ P e, Disjoint (P e) (neighbors T R x) := by
    intro e he
    obtain ⟨htwo,hfour,hoff⟩ := hD e he
    refine ⟨?_,hfour.le,?_⟩
    · intro x hx
      have hp := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hp.1,fun h => hoff x h hp.2⟩
    · intro x hx
      exact disjoint_left.mpr (fun _ hy => support_independent htwo hoff x hx _ hy)
  obtain ⟨X,hX,hi,hc⟩ := SharpThin.select (neighbors T R) 4 (2*R.card) (T \ R) D P
    (fun _ hx => neighbors_card cap hRT hx)
    (fun x _ h => (mem_neighbors.mp h).1 rfl)
    (fun _ hx _ hy => (symmetric_on hx hy).mp) hP
  exact ⟨X,hX,direction_injective hX hi,hc⟩

end SimultaneousPencils

namespace GrowingRoots
open Finset
open scoped Classical BigOperators
open OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3
variable {α β : Type*} [DecidableEq α]

/-- The factorial cancels when root sets are measured as unordered subsets. -/
theorem normalized_common_rows {U : Finset α} {H : Finset β} (f : β → Finset α) {n m r : ℕ}
    (hm : 0 < m) (hsize : m * (2*r) ≤ n)
    (hsub : ∀ e ∈ H, f e ⊆ U) (hdeg : ∀ e ∈ H, n ≤ m * (f e).card) :
    H.card * n.choose r ≤ (2*m)^r * ∑ R ∈ U.powersetCard r,
      (H.filter (fun e => R ⊆ f e)).card := by
  have hchoose := n.descFactorial_le_pow r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hchoose
  have hraw := common_rows_moment f hm hsize hsub hdeg
  apply Nat.le_of_mul_le_mul_left (c := r.factorial) _ (Nat.factorial_pos r)
  calc
    r.factorial * (H.card * n.choose r) = H.card * (r.factorial * n.choose r) := by ring
    _ ≤ H.card * n^r := Nat.mul_le_mul_left _ hchoose
    _ ≤ _ := hraw
    _ = _ := by ring

/-- The same explicit denominator governs both root-set density and pair density. -/
def cost (c r : ℕ) := 2*c^2*(2*c^2)^r

/-- A positive density of all r-root sets supports a positive density of all opposite pairs. -/
theorem normalized_popularity {U : Finset α} {D : Finset (Finset α)} {n c r : ℕ}
    (hD : D ⊆ U.powersetCard 3) (hc : 0 < c) (hn : 0 < n) (hU : U.card ≤ n)
    (hsize : c^2 * (2*r) ≤ n)
    (henergy : 9*n^5 ≤ c^2 * ∑ v ∈ U, (D.filter (v ∈ ·)).card^2) :
    ∃ A ⊆ U.powersetCard r, (n.choose r) ≤ cost c r * A.card ∧
      ∀ R ∈ A, ∃ E ⊆ U.powersetCard 2, n^2 ≤ cost c r * E.card ∧
        ∀ e ∈ E, ∀ v ∈ R, e ∈ ((D.filter (v ∈ ·)).image (·.erase v)) := by
  classical
  let P := U.powersetCard 2
  let f := fun e : Finset α => U.filter (fun v => e ∈ ((D.filter (v ∈ ·)).image (·.erase v)))
  let m := c^2
  have hm : 0 < m := pow_pos hc _
  have hP : P.card ≤ n^2 := by
    dsimp [P]; rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hU _)
  have hL (v : α) : ((D.filter (v ∈ ·)).image (·.erase v)) ⊆ P := (link_uniform hD v).trans (powersetCard_mono (erase_subset ..))
  have hrow (v : α) :
      bipartiteAbove (fun v e => e ∈ ((D.filter (v ∈ ·)).image (·.erase v))) P v = ((D.filter (v ∈ ·)).image (·.erase v)) := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hL v h,h⟩⟩
  have hin : (∑ v ∈ U, (((D.filter (v ∈ ·)).image (·.erase v))).card) = ∑ e ∈ P, (f e).card := calc
    _ = ∑ v ∈ U, (bipartiteAbove (fun v e => e ∈ ((D.filter (v ∈ ·)).image (·.erase v))) P v).card := by simp only [hrow]
    _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have hmoment : (∑ v ∈ U, (D.filter (v ∈ ·)).card^2) ≤ n^2 * ∑ e ∈ P, (f e).card := by
    rw [← hin, mul_sum]
    apply sum_le_sum
    intro v _
    rw [← card_link, sq]
    exact Nat.mul_le_mul_right _ ((card_le_card (hL v)).trans hP)
  have htotal : 9*n^3 ≤ m * ∑ e ∈ P, (f e).card := by
    apply Nat.le_of_mul_le_mul_left (c := n^2) _ (pow_pos hn _)
    calc
      n^2*(9*n^3) = 9*n^5 := by ring
      _ ≤ m * _ := henergy
      _ ≤ m * (n^2 * ∑ e ∈ P, (f e).card) := Nat.mul_le_mul_left _ hmoment
      _ = _ := by ring
  let H := P.filter (fun e => n ≤ m * (f e).card)
  let L := P.filter (fun e => ¬ n ≤ m * (f e).card)
  have hsum : (∑ e ∈ H, m*(f e).card) + (∑ e ∈ L, m*(f e).card) = ∑ e ∈ P, m*(f e).card :=
    sum_filter_add_sum_filter_not _ _ _
  have hhi : (∑ e ∈ H, m*(f e).card) ≤ H.card * (m*n) := by
    calc
      _ ≤ ∑ _ ∈ H, m*n := sum_le_sum (fun e _ => Nat.mul_le_mul_left _ ((card_le_card (filter_subset _ _)).trans hU))
      _ = _ := by simp
  have hlo : (∑ e ∈ L, m*(f e).card) ≤ n^2 * n := by
    calc
      _ ≤ ∑ _ ∈ L, n := sum_le_sum (fun e he => le_of_lt (lt_of_not_ge (mem_filter.mp he).2))
      _ = L.card * n := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hP)
  rw [mul_sum, ← hsum] at htotal
  have hmass : n^2 ≤ m * H.card := by
    apply Nat.le_of_mul_le_mul_right (c := n) _ hn
    have hadd := htotal.trans (Nat.add_le_add hhi hlo)
    nlinarith only [hadd]
  let Q := U.powersetCard r
  let G := fun R : Finset α => H.filter (fun e => R ⊆ f e)
  let q := m * (2*m)^r
  have hQ : Q.card ≤ n.choose r := by
    dsimp [Q]; rw [card_powersetCard]
    exact Nat.choose_le_choose r hU
  have hg (R : Finset α) : (G R).card ≤ n^2 :=
    (card_le_card ((filter_subset _ H).trans (filter_subset _ P))).trans hP
  have hmom := normalized_common_rows (U := U) (H := H) f hm hsize
    (fun e _ => filter_subset _ _) (fun e he => (mem_filter.mp he).2)
  have hagg : n^2 * (n.choose r) ≤ q * ∑ R ∈ Q, (G R).card := calc
    _ ≤ (m * H.card) * (n.choose r) := Nat.mul_le_mul_right _ hmass
    _ = m * (H.card * (n.choose r)) := mul_assoc ..
    _ ≤ m * ((2*m)^r * ∑ R ∈ Q, (G R).card) := Nat.mul_le_mul_left _ hmom
    _ = _ := by dsimp [q]; ring
  let A := Q.filter (fun R => n^2 ≤ (2*q)*(G R).card)
  let Z := Q.filter (fun R => ¬ n^2 ≤ (2*q)*(G R).card)
  have hsplit : (∑ R ∈ A, (2*q)*(G R).card) + (∑ R ∈ Z, (2*q)*(G R).card) =
      ∑ R ∈ Q, (2*q)*(G R).card := sum_filter_add_sum_filter_not _ _ _
  have ha : (∑ R ∈ A, (2*q)*(G R).card) ≤ A.card * ((2*q)*n^2) := calc
    _ ≤ ∑ _ ∈ A, (2*q)*n^2 := sum_le_sum fun R _ => Nat.mul_le_mul_left _ (hg R)
    _ = _ := by simp
  have hz : (∑ R ∈ Z, (2*q)*(G R).card) ≤ (n.choose r) * n^2 := calc
    _ ≤ ∑ _ ∈ Z, n^2 := sum_le_sum fun R hR => le_of_lt (lt_of_not_ge (mem_filter.mp hR).2)
    _ = Z.card * n^2 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ Q)).trans hQ)
  refine ⟨A,filter_subset _ _, ?_, ?_⟩
  · have hstrong := Nat.mul_le_mul_left 2 hagg
    rw [← mul_assoc 2 q _, mul_sum, ← hsplit] at hstrong
    have hadd := hstrong.trans (Nat.add_le_add ha hz)
    change n.choose r ≤ (2*m*(2*m)^r) * A.card
    rw [mul_assoc 2 m _]
    change n.choose r ≤ (2*q)*A.card
    apply Nat.le_of_mul_le_mul_right (c := n^2) _ (pow_pos hn _)
    nlinarith only [hadd]
  · intro R hR
    have hpopular : n^2 ≤ cost c r * (G R).card := by
      simpa only [cost, q, m, mul_assoc] using (mem_filter.mp hR).2
    refine ⟨G R,(filter_subset _ H).trans (filter_subset _ P), hpopular, ?_⟩
    intro e he v hv
    exact (mem_filter.mp ((mem_filter.mp he).2 hv)).2

end GrowingRoots

namespace GrowingRoots
open EuclideanGeometry Finset
open scoped Classical BigOperators

/-- A positive fraction of r-root sets each supports a common radial
transversal retaining many opposite pairs together with the entire four-point
support. Root counts use the binomial normalization before thinning. -/
theorem normalized_radial_popularity {T U : Finset ℝ²} {D : Finset (Finset ℝ²)} {c r : ℕ}
    (hUT : U ⊆ T) (hD : D ⊆ U.powersetCard 3)
    (htri : ∀ s ∈ D, ¬ Collinear ℝ (s : Set ℝ²) ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
      line[ℝ,x,y] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hcap : NonCollinearFor 5 (T : Set ℝ²)) (hc : 0 < c) (hr : 0 < r)
    (hsize : c^2*(2*r) ≤ T.card)
    (henergy : 9*T.card^5 ≤ c^2 * ∑ v ∈ U, (D.filter (v ∈ ·)).card^2) :
    ∃ A ⊆ U.powersetCard r, T.card.choose r ≤ cost c r * A.card ∧
      ∀ R ∈ A, ∃ X ⊆ T \ R,
        (∀ v ∈ R, Set.InjOn (fun x : ℝ² => line[ℝ,v,x]) (X : Set ℝ²)) ∧
        ∃ F ⊆ X.powersetCard 2, T.card^2 ≤ (cost c r * (2*r+1)^4) * F.card ∧
          ∀ e ∈ F,
            (T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²))).card = 4 ∧
            T.filter (fun z => z ∈ affineSpan ℝ (e : Set ℝ²)) ⊆ X ∧
            (∀ v ∈ R, insert v e ∈ D ∧ ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²)) := by
  have hTpos : 0 < T.card := lt_of_lt_of_le (by positivity) hsize
  obtain ⟨A,hA,hAcount,hfamilies⟩ := normalized_popularity hD hc hTpos (card_le_card hUT) hsize henergy
  refine ⟨A,hA,hAcount,?_⟩
  intro R hR
  obtain ⟨hRU,hRcard⟩ := mem_powersetCard.mp (hA hR)
  obtain ⟨E,hEU,hEcard,hcommon⟩ := hfamilies R hR
  obtain ⟨v₀,hv₀⟩ := card_pos.mp (show 0 < R.card by omega)
  let S (e : Finset ℝ²) := T.filter fun z => z ∈ affineSpan ℝ (e : Set ℝ²)
  have facts (e : Finset ℝ²) (he : e ∈ E) (v : ℝ²) (hv : v ∈ R) :
      e.card = 2 ∧ v ∉ affineSpan ℝ (e : Set ℝ²) ∧ (S e).card = 4 ∧
      e ⊆ S e ∧ insert v e ∈ D ∧
      ∀ x ∈ e, line[ℝ,v,x] ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    obtain ⟨hesub,htwo⟩ := mem_powersetCard.mp (hEU he)
    obtain ⟨s,hs,hpair⟩ := mem_image.mp (hcommon e he v hv)
    have hvs := (mem_filter.mp hs).2
    have htriangle : insert v e ∈ D := by rw [← hpair, insert_erase hvs]; exact (mem_filter.mp hs).1
    have hnot : v ∉ e := hpair ▸ notMem_erase v s
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp htwo
    obtain ⟨hnc,hline⟩ := htri _ htriangle
    have hL := hline x (by simp) y (by simp) hxy
    have hroot : v ∉ line[ℝ,x,y] := by
      intro hvL
      apply hnc
      simpa only [coe_insert, coe_singleton] using
        (collinear_insert_iff_of_mem_affineSpan hvL).mpr (collinear_pair ℝ x y)
    have hset : (↑(S {x,y}) : Set ℝ²) = (line[ℝ,x,y] : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext p
      simp [S, and_comm]
    refine ⟨htwo, by simpa only [coe_pair] using hroot, ?_, ?_, htriangle, ?_⟩
    · rw [← Set.ncard_coe_finset,hset]
      exact hL.2
    · intro p hp
      exact mem_filter.mpr ⟨hUT (hesub hp), subset_affineSpan ℝ _ hp⟩
    · intro p hp
      exact hline v (mem_insert_self ..) p (mem_insert_of_mem hp) (fun h => hnot (h ▸ hp))
  obtain ⟨X,hX,hdir,hthin⟩ := SimultaneousPencils.four_point_thinning T R hcap (hRU.trans hUT) E
    (fun e he => ⟨(facts e he v₀ hv₀).1,(facts e he v₀ hv₀).2.2.1,fun v hv => (facts e he v hv).2.1⟩)
  let F := E.filter (fun (e : Finset ℝ²) => S e ⊆ X)
  change E.card ≤ (2*R.card+1)^4 * F.card at hthin
  rw [hRcard] at hthin
  refine ⟨X,hX,hdir,F,?_,?_,?_⟩
  · intro e he
    obtain ⟨heE,hsX⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨(facts e heE v₀ hv₀).2.2.2.1.trans hsX,(facts e heE v₀ hv₀).1⟩
  · simpa only [mul_assoc] using hEcard.trans (Nat.mul_le_mul_left (cost c r) hthin)
  · intro e he
    obtain ⟨heE,hSX⟩ := mem_filter.mp he
    exact ⟨(facts e heE v₀ hv₀).2.2.1,hSX,fun v hv => (facts e heE v hv).2.2.2.2⟩

end GrowingRoots

namespace LogExtraction
/-- Absorb the exponential common-root cost and the fourth-power thinning
cost into less than one tenth of the power of n. -/
theorem extraction_budget {c M r n : ℕ} (hr : 1 ≤ r)
    (hM : 20*(Nat.log 2 (2*c^2)+1)+121 ≤ M) (hn : 2^(M*r) ≤ n) :
    c^2*(2*r) ≤ n ∧ (GrowingRoots.cost c r * (2*r+1)^4)^10 < n := by
  let A := 2*c^2
  let l := Nat.log 2 A + 1
  have hA : A ≤ 2^l := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A).le
  let e := l+l*r+4*(2*r+1)
  have ha : l+4 ≤ (l+4)*r := Nat.le_mul_of_pos_right _ hr
  have hsmall : 10*e ≤ (20*l+120)*r := by dsimp [e]; nlinarith only [ha]
  have hex : 10*e < M*r := hsmall.trans_lt <|
    Nat.mul_lt_mul_of_pos_right (by change 20*l+121 ≤ M at hM; omega) hr
  have hb : A*A^r*(2*r+1)^4 ≤ 2^e := calc
    _ ≤ (2^l)*(2^l)^r*(2^(2*r+1))^4 := Nat.mul_le_mul
      (Nat.mul_le_mul hA (Nat.pow_le_pow_left hA r))
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4)
    _ = 2^e := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]; dsimp [e]; congr 1; ring
  constructor
  · calc
      c^2*(2*r) = A*r := by dsimp [A]; ring
      _ ≤ 2^l*2^r := Nat.mul_le_mul hA Nat.lt_two_pow_self.le
      _ = 2^(l+r) := (pow_add ..).symm
      _ ≤ 2^(M*r) := Nat.pow_le_pow_right (by decide) (by dsimp [e] at hex; omega)
      _ ≤ n := hn
  · calc
      _ ≤ (2^e)^10 := Nat.pow_le_pow_left hb _
      _ = 2^(10*e) := by rw [← pow_mul,Nat.mul_comm e 10]
      _ < 2^(M*r) := Nat.pow_lt_pow_right (by decide) hex
      _ ≤ n := hn

/-- The one-tenth-power loss leaves strictly more than n^(19/10) pairs,
stated with natural powers on both sides. -/
theorem retained_pair_power {n K F : ℕ} (hn : 0 < n) (hloss : K^10 < n)
    (hretain : n^2 ≤ K*F) : n^19 < F^10 := by
  have hF : 0 < F := by
    by_contra! hz
    have hzero : F=0 := by omega
    simp [hzero,hn.ne'] at hretain
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    n*n^19 = (n^2)^10 := by ring
    _ ≤ (K*F)^10 := Nat.pow_le_pow_left hretain _
    _ = K^10*F^10 := mul_pow ..
    _ < n*F^10 := Nat.mul_lt_mul_of_pos_right hloss (pow_pos hF _)

end LogExtraction

namespace GrowingRoots
theorem count_gap {n a m K : ℕ} (hpos : 0 < m) (hK : K^10 < n)
    (hm : m ≤ K*a) : m^10 < n*a^10 := by
  have ha : 0 < a := by
    by_contra! hz
    simp [show a = 0 by omega] at hm
    omega
  calc
    m^10 ≤ (K*a)^10 := Nat.pow_le_pow_left hm _
    _ = K^10 * a^10 := mul_pow _ _ _
    _ < n*a^10 := Nat.mul_lt_mul_of_pos_right hK (pow_pos ha _)

end GrowingRoots

open EuclideanGeometry Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R3_H2_R3.H1 := by
  intro s hs
  obtain ⟨c,hc,N,hN⟩ := PairEnergy.dense_pairs_force_energy s hs
  refine ⟨20*(Nat.log 2 (2*c^2)+1)+121,by omega,?_⟩
  intro M hM
  refine ⟨N,?_⟩
  intro T hn hcap E hE hsupport hdense r hr hlo _hhi
  obtain ⟨D,hD,htri,henergy⟩ := hN T hn hcap E hE hsupport hdense
  obtain ⟨hsz,hbudget⟩ := LogExtraction.extraction_budget (c := c) hr hM hlo
  obtain ⟨A,hA,hroot,hfamilies⟩ := GrowingRoots.normalized_radial_popularity
    (U := T) (r := r) (subset_refl T) hD htri hcap hc hr hsz henergy
  have hrn : r ≤ T.card := by
    have hp : 1 ≤ c^2 := pow_pos hc _
    nlinarith only [hsz, Nat.mul_le_mul_right (2*r) hp]
  have hK : (GrowingRoots.cost c r)^10 < T.card := lt_of_le_of_lt
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2*r+1)^4)) _) hbudget
  refine ⟨A,hA,GrowingRoots.count_gap (Nat.choose_pos hrn) hK hroot,?_⟩
  intro R hR
  obtain ⟨X,hX,hdir,F,hF,hcount,hgeom⟩ := hfamilies R hR
  refine ⟨X,hX,hdir,F,hF,LogExtraction.retained_pair_power
    (lt_of_le_of_lt (Nat.zero_le _) hbudget) hbudget hcount,?_⟩
  intro e he
  exact ⟨(hgeom e he).1,(hgeom e he).2.1,fun v hv => ((hgeom e he).2.2 v hv).2⟩
