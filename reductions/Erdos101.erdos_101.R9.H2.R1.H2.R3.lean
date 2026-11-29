import OMAReductions.R_Erdos101_erdos_101_R9_H2_R1
import Mathlib

-- Reduction Erdos101.erdos_101.R9.H2.R1.H2.R3 of step Erdos101.erdos_101.R9.H2.R1.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/16 Density Closure and Projective-to-Affine Chart Dehomogenization

Reduces `Erdos101.erdos_101.R9.H2.R1.H2` (sparsity of strictly four-partite minimum-degree
four-point central-plane cores `(V, Vp, W')` in `ℝ³`) by proving unconditionally:

1. **Exact four-partite plane-fiber uniqueness**: every `w ∈ W'` has `4` orthogonal vectors in `V`
   and meets each of the four pairwise disjoint parts `Vp 0, Vp 1, Vp 2, Vp 3 ⊆ V`, forcing
   `((Vp i).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 1` for every `i : Fin 4`.
2. **Pairwise part-product cap (`W'.card ≤ (Vp i).card * (Vp j).card`)**: via
   `OMA.R_Erdos101_erdos_101_R9_H2_R1.central_plane_unique_of_indep_pair`, distinct normals
   `w1, w2 ∈ W'` cannot share both their `Vp i`-vector and their `Vp j`-vector (`i ≠ j`),
   making the map `w ↦ (v_i(w), v_j(w))` injective into `Vp i ×ˢ Vp j`.
3. **Sharp universal density closure (`16 * W'.card ≤ V.card ^ 2`)**: summing over all six
   unordered pairs `{i, j} ⊆ Fin 4` and applying the variance identity
   `3 * (a0 + a1 + a2 + a3)^2 - 8 * ∑_{i < j} a_i a_j = ∑_{i < j} (a_i - a_j)^2 ≥ 0`
   together with `a0 + a1 + a2 + a3 ≤ V.card` closes every density `1 / 16 < δ` unconditionally
   with `N = 1`.

This splits the remaining regime `0 < δ ≤ 1 / 16` cleanly into:
- `H1`: Projective hyperplane avoidance and affine chart dehomogenization (`ℝ³ \ {0} → ℝ²`),
  mapping `(V, Vp, W')` injectively onto a five-free four-partite affine four-point line system
  in `Fin 2 → ℝ` preserving every incidence relation;
- `H2`: Sparsity of strictly four-partite minimum-degree affine four-point line systems in
  `Fin 2 → ℝ` for densities `0 < δ ≤ 1 / 16`.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R3

open Finset
open scoped BigOperators Classical

/-- Projective hyperplane avoidance and affine chart dehomogenization: any finite pairwise
linearly independent five-free central-plane core `(V, Vp, W')` in `ℝ³` admits an affine chart
`φ : (Fin 3 → ℝ) → (Fin 2 → ℝ)` and line map `ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)` injecting `V`
into a five-free set `V.image φ` and injecting `W'` into nontrivial affine lines
`L 0 * p 0 + L 1 * p 1 + L 2 = 0` with exact incidence equivalence on `V × W'`. -/
def H1 : Prop :=
  ∀ (V : Finset (Fin 3 → ℝ)),
    (∀ v ∈ V, v ≠ 0) →
    (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
    (∀ w : Fin 3 → ℝ, w ≠ 0 →
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
    ∀ (Vp : Fin 4 → Finset (Fin 3 → ℝ)),
      (∀ i, Vp i ⊆ V) →
      (∀ i j, i ≠ j → Disjoint (Vp i) (Vp j)) →
      ∀ (W' : Finset (Fin 3 → ℝ)),
        (∀ w ∈ W', w ≠ 0 ∧
          (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 ∧
          ∀ i : Fin 4, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) →
        (∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
        ∃ (φ : (Fin 3 → ℝ) → (Fin 2 → ℝ)) (ψ : (Fin 3 → ℝ) → (Fin 3 → ℝ)),
          Set.InjOn φ (V : Set (Fin 3 → ℝ)) ∧
          Set.InjOn ψ (W' : Set (Fin 3 → ℝ)) ∧
          (∀ L : Fin 3 → ℝ, (L 0 ≠ 0 ∨ L 1 ≠ 0) →
            ((V.image φ).filter (fun p => L 0 * p 0 + L 1 * p 1 + L 2 = 0)).card ≤ 4) ∧
          (∀ w ∈ W', (ψ w) 0 ≠ 0 ∨ (ψ w) 1 ≠ 0) ∧
          (∀ w ∈ W', ∀ v ∈ V,
            (ψ w) 0 * (φ v) 0 + (ψ w) 1 * (φ v) 1 + (ψ w) 2 = 0 ↔
              w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)

/-- Sparsity of strictly four-partite minimum-degree affine four-point line systems in
`Fin 2 → ℝ` for densities `0 < δ ≤ 1 / 16`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 16 → ∃ N : ℕ, ∀ (S : Finset (Fin 2 → ℝ)),
    N ≤ S.card →
    (∀ L : Fin 3 → ℝ, (L 0 ≠ 0 ∨ L 1 ≠ 0) →
      (S.filter (fun p => L 0 * p 0 + L 1 * p 1 + L 2 = 0)).card ≤ 4) →
    ∀ (Sp : Fin 4 → Finset (Fin 2 → ℝ)),
      (∀ i, Sp i ⊆ S) →
      (∀ i j, i ≠ j → Disjoint (Sp i) (Sp j)) →
      (∀ i : Fin 4, δ * (S.card : ℝ) ≤ ((Sp i).card : ℝ)) →
      ∀ (L' : Finset (Fin 3 → ℝ)),
        (∀ L ∈ L', (L 0 ≠ 0 ∨ L 1 ≠ 0) ∧
          (S.filter (fun p => L 0 * p 0 + L 1 * p 1 + L 2 = 0)).card = 4 ∧
          ∀ i : Fin 4, ((Sp i).filter (fun p => L 0 * p 0 + L 1 * p 1 + L 2 = 0)).card = 1) →
        (∀ i : Fin 4, ∀ p ∈ Sp i,
          δ * (S.card : ℝ) ≤
            ((L'.filter (fun L => L 0 * p 0 + L 1 * p 1 + L 2 = 0)).card : ℝ)) →
        (L'.card : ℝ) < δ * (S.card : ℝ) ^ 2

lemma card_part_fiber_eq_one {V : Finset (Fin 3 → ℝ)} {Vp : Fin 4 → Finset (Fin 3 → ℝ)}
    {w : Fin 3 → ℝ}
    (hVpSub : ∀ i, Vp i ⊆ V)
    (hVpDisj : ∀ i j, i ≠ j → Disjoint (Vp i) (Vp j))
    (hcard4 : (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4)
    (hhit : ∀ i : Fin 4, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    (i : Fin 4) :
    ((Vp i).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 1 := by
  let F (j : Fin 4) : Finset (Fin 3 → ℝ) :=
    (Vp j).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
  have hpos : ∀ j : Fin 4, 1 ≤ (F j).card := by
    intro j
    obtain ⟨v, hv, horth⟩ := hhit j
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, horth⟩⟩
  have hsub : F 0 ∪ F 1 ∪ F 2 ∪ F 3 ⊆
      V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0) := by
    intro v hv
    simp only [F, Finset.mem_union, Finset.mem_filter] at hv ⊢
    rcases hv with (((⟨h, ho⟩ | ⟨h, ho⟩) | ⟨h, ho⟩) | ⟨h, ho⟩)
    · exact ⟨hVpSub 0 h, ho⟩
    · exact ⟨hVpSub 1 h, ho⟩
    · exact ⟨hVpSub 2 h, ho⟩
    · exact ⟨hVpSub 3 h, ho⟩
  have hdisj : ∀ a b : Fin 4, a ≠ b → Disjoint (F a) (F b) := fun a b hab =>
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hVpDisj a b hab)
  have h012 : Disjoint (F 0 ∪ F 1) (F 2) :=
    Finset.disjoint_union_left.mpr ⟨hdisj 0 2 (by decide), hdisj 1 2 (by decide)⟩
  have h0123 : Disjoint (F 0 ∪ F 1 ∪ F 2) (F 3) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj 0 3 (by decide), hdisj 1 3 (by decide)⟩,
        hdisj 2 3 (by decide)⟩
  have hle : (F 0).card + (F 1).card + (F 2).card + (F 3).card ≤ 4 := by
    calc
      (F 0).card + (F 1).card + (F 2).card + (F 3).card = (F 0 ∪ F 1 ∪ F 2 ∪ F 3).card := by
        rw [Finset.card_union_of_disjoint h0123, Finset.card_union_of_disjoint h012,
          Finset.card_union_of_disjoint (hdisj 0 1 (by decide))]
      _ ≤ (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card := Finset.card_le_card hsub
      _ = 4 := hcard4
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  have h3 := hpos 3
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi4 with rfl | rfl | rfl | rfl <;> change (F _).card = 1 <;> omega

lemma card_planes_le_part_mul {V W' : Finset (Fin 3 → ℝ)} {Vp : Fin 4 → Finset (Fin 3 → ℝ)}
    (hVne0 : ∀ v ∈ V, v ≠ 0)
    (hVindep : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hVpSub : ∀ i, Vp i ⊆ V)
    (hVpDisj : ∀ i j, i ≠ j → Disjoint (Vp i) (Vp j))
    (hW' : ∀ w ∈ W', w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 ∧
      ∀ i : Fin 4, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    (hW'indep : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2)
    {i j : Fin 4} (hij : i ≠ j) :
    W'.card ≤ (Vp i).card * (Vp j).card := by
  let f : (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun w =>
    if hw : w ∈ W' then
      (Classical.choose ((hW' w hw).2.2 i), Classical.choose ((hW' w hw).2.2 j))
    else (0, 0)
  have hmem : W'.image f ⊆ Vp i ×ˢ Vp j := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    dsimp only [f]
    rw [dif_pos hw]
    exact Finset.mem_product.mpr
      ⟨(Classical.choose_spec ((hW' w hw).2.2 i)).1, (Classical.choose_spec ((hW' w hw).2.2 j)).1⟩
  have hinj : Set.InjOn f (W' : Set (Fin 3 → ℝ)) := by
    intro w1 hw1 w2 hw2 hfeq
    by_contra hne
    have h1 := hw1
    have h2 := hw2
    simp only [Finset.mem_coe] at h1 h2
    dsimp only [f] at hfeq
    rw [dif_pos h1, dif_pos h2] at hfeq
    rcases Prod.mk.inj hfeq with ⟨hu_eq, hv_eq⟩
    set u := Classical.choose ((hW' w1 h1).2.2 i)
    set v := Classical.choose ((hW' w1 h1).2.2 j)
    have hu1 := Classical.choose_spec ((hW' w1 h1).2.2 i)
    have hv1 := Classical.choose_spec ((hW' w1 h1).2.2 j)
    have hu2 := Classical.choose_spec ((hW' w2 h2).2.2 i)
    have hv2 := Classical.choose_spec ((hW' w2 h2).2.2 j)
    have hu_mem : u ∈ Vp i := hu1.1
    have hv_mem : v ∈ Vp j := hv1.1
    have huV : u ∈ V := hVpSub i hu_mem
    have hvV : v ∈ V := hVpSub j hv_mem
    have huv : u ≠ v := fun h => Finset.disjoint_left.mp (hVpDisj i j hij) hu_mem (h ▸ hv_mem)
    have h2u : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0 := by
      rw [hu_eq]
      exact hu2.2
    have h2v : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0 := by
      rw [hv_eq]
      exact hv2.2
    obtain ⟨t, ht⟩ := OMA.R_Erdos101_erdos_101_R9_H2_R1.central_plane_unique_of_indep_pair
      (hVne0 v hvV) (hVindep u huV v hvV huv) (hW' w2 h2).1 hu1.2 hv1.2 h2u h2v
    exact hW'indep w1 h1 w2 h2 hne t ht
  calc
    W'.card = (W'.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Vp i ×ˢ Vp j).card := Finset.card_le_card hmem
    _ = (Vp i).card * (Vp j).card := Finset.card_product (Vp i) (Vp j)

lemma card_planes_sixteen_mul_le {V W' : Finset (Fin 3 → ℝ)} {Vp : Fin 4 → Finset (Fin 3 → ℝ)}
    (hVne0 : ∀ v ∈ V, v ≠ 0)
    (hVindep : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v)
    (hVpSub : ∀ i, Vp i ⊆ V)
    (hVpDisj : ∀ i j, i ≠ j → Disjoint (Vp i) (Vp j))
    (hW' : ∀ w ∈ W', w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 ∧
      ∀ i : Fin 4, ∃ v ∈ Vp i, w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
    (hW'indep : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) :
    16 * W'.card ≤ V.card ^ 2 := by
  have h01 := card_planes_le_part_mul hVne0 hVindep hVpSub hVpDisj hW' hW'indep (i := 0) (j := 1) (by decide)
  have h02 := card_planes_le_part_mul hVne0 hVindep hVpSub hVpDisj hW' hW'indep (i := 0) (j := 2) (by decide)
  have h03 := card_planes_le_part_mul hVne0 hVindep hVpSub hVpDisj hW' hW'indep (i := 0) (j := 3) (by decide)
  have h12 := card_planes_le_part_mul hVne0 hVindep hVpSub hVpDisj hW' hW'indep (i := 1) (j := 2) (by decide)
  have h13 := card_planes_le_part_mul hVne0 hVindep hVpSub hVpDisj hW' hW'indep (i := 1) (j := 3) (by decide)
  have h23 := card_planes_le_part_mul hVne0 hVindep hVpSub hVpDisj hW' hW'indep (i := 2) (j := 3) (by decide)
  have h012 : Disjoint (Vp 0 ∪ Vp 1) (Vp 2) :=
    Finset.disjoint_union_left.mpr ⟨hVpDisj 0 2 (by decide), hVpDisj 1 2 (by decide)⟩
  have h0123 : Disjoint (Vp 0 ∪ Vp 1 ∪ Vp 2) (Vp 3) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hVpDisj 0 3 (by decide), hVpDisj 1 3 (by decide)⟩,
        hVpDisj 2 3 (by decide)⟩
  have hunion_sub : Vp 0 ∪ Vp 1 ∪ Vp 2 ∪ Vp 3 ⊆ V :=
    Finset.union_subset (Finset.union_subset (Finset.union_subset (hVpSub 0) (hVpSub 1)) (hVpSub 2)) (hVpSub 3)
  have hsum_le : (Vp 0).card + (Vp 1).card + (Vp 2).card + (Vp 3).card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint (hVpDisj 0 1 (by decide)),
      ← Finset.card_union_of_disjoint h012, ← Finset.card_union_of_disjoint h0123]
    exact Finset.card_le_card hunion_sub
  zify at h01 h02 h03 h12 h13 h23 hsum_le ⊢
  nlinarith [sq_nonneg (((Vp 0).card : ℤ) - ((Vp 1).card : ℤ)),
    sq_nonneg (((Vp 0).card : ℤ) - ((Vp 2).card : ℤ)),
    sq_nonneg (((Vp 0).card : ℤ) - ((Vp 3).card : ℤ)),
    sq_nonneg (((Vp 1).card : ℤ) - ((Vp 2).card : ℤ)),
    sq_nonneg (((Vp 1).card : ℤ) - ((Vp 3).card : ℤ)),
    sq_nonneg (((Vp 2).card : ℤ) - ((Vp 3).card : ℤ))]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R1.H2 := by
  intro h1 h2 δ hδ
  by_cases hbig : 1 / 16 < δ
  · refine ⟨1, fun V hN hVne0 hVindep _ Vp hVpSub hVpDisj _ W' hW' hW'indep _ => ?_⟩
    have h16 := card_planes_sixteen_mul_le hVne0 hVindep hVpSub hVpDisj hW' hW'indep
    have h16R : (16 : ℝ) * (W'.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast h16
    have hVpos : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hN
    have hV2 : (0 : ℝ) < (V.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have hle16 : δ ≤ 1 / 16 := not_lt.mp hbig
    obtain ⟨N, hN⟩ := h2 δ hδ hle16
    refine ⟨N, fun V hVN hVne0 hVindep h5 Vp hVpSub hVpDisj hVpCard W' hW' hW'indep hDeg => ?_⟩
    obtain ⟨φ, ψ, hφinj, hψinj, h5aff, hLnt, hinc⟩ :=
      h1 V hVne0 hVindep h5 Vp hVpSub hVpDisj W' hW' hW'indep
    set S := V.image φ
    let Sp : Fin 4 → Finset (Fin 2 → ℝ) := fun i => (Vp i).image φ
    set L' := W'.image ψ
    have hScard : S.card = V.card := Finset.card_image_of_injOn hφinj
    have hLcard : L'.card = W'.card := Finset.card_image_of_injOn hψinj
    have hSpCard : ∀ i : Fin 4, (Sp i).card = (Vp i).card := fun i =>
      Finset.card_image_of_injOn (hφinj.mono (hVpSub i))
    have hSpSub : ∀ i : Fin 4, Sp i ⊆ S := fun i => Finset.image_subset_image (hVpSub i)
    have hSpDisj : ∀ i j : Fin 4, i ≠ j → Disjoint (Sp i) (Sp j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨v2, hv2, heq⟩ := Finset.mem_image.mp hp2
      have hveq : v2 = v1 := hφinj (hVpSub j hv2) (hVpSub i hv1) heq
      exact Finset.disjoint_left.mp (hVpDisj i j hij) hv1 (hveq ▸ hv2)
    have hL'prop : ∀ L ∈ L', (L 0 ≠ 0 ∨ L 1 ≠ 0) ∧
        (S.filter (fun p => L 0 * p 0 + L 1 * p 1 + L 2 = 0)).card = 4 ∧
        ∀ i : Fin 4, ((Sp i).filter (fun p => L 0 * p 0 + L 1 * p 1 + L 2 = 0)).card = 1 := by
      intro L hL
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hL
      refine ⟨hLnt w hw, ?_, fun i => ?_⟩
      · have hfilt : S.filter (fun p => (ψ w) 0 * p 0 + (ψ w) 1 * p 1 + (ψ w) 2 = 0) =
            (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).image φ := by
          ext p
          simp only [S, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨v, hv, rfl⟩, hp⟩
            exact ⟨v, ⟨hv, (hinc w hw v hv).mp hp⟩, rfl⟩
          · rintro ⟨v, ⟨hv, hwv⟩, rfl⟩
            exact ⟨⟨v, hv, rfl⟩, (hinc w hw v hv).mpr hwv⟩
        rw [hfilt, Finset.card_image_of_injOn (hφinj.mono (Finset.filter_subset _ V))]
        exact (hW' w hw).2.1
      · have hfilt : (Sp i).filter (fun p => (ψ w) 0 * p 0 + (ψ w) 1 * p 1 + (ψ w) 2 = 0) =
            ((Vp i).filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).image φ := by
          ext p
          simp only [Sp, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨v, hv, rfl⟩, hp⟩
            exact ⟨v, ⟨hv, (hinc w hw v (hVpSub i hv)).mp hp⟩, rfl⟩
          · rintro ⟨v, ⟨hv, hwv⟩, rfl⟩
            exact ⟨⟨v, hv, rfl⟩, (hinc w hw v (hVpSub i hv)).mpr hwv⟩
        rw [hfilt,
          Finset.card_image_of_injOn (hφinj.mono ((Finset.filter_subset _ (Vp i)).trans (hVpSub i)))]
        exact card_part_fiber_eq_one hVpSub hVpDisj (hW' w hw).2.1 (hW' w hw).2.2 i
    have hL'deg : ∀ i : Fin 4, ∀ p ∈ Sp i,
        δ * (S.card : ℝ) ≤
          ((L'.filter (fun L => L 0 * p 0 + L 1 * p 1 + L 2 = 0)).card : ℝ) := by
      intro i p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      have hfilt : L'.filter (fun L => L 0 * (φ v) 0 + L 1 * (φ v) 1 + L 2 = 0) =
          (W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).image ψ := by
        ext L
        simp only [L', Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨w, hw, rfl⟩, hL⟩
          exact ⟨w, ⟨hw, (hinc w hw v (hVpSub i hv)).mp hL⟩, rfl⟩
        · rintro ⟨w, ⟨hw, hwv⟩, rfl⟩
          exact ⟨⟨w, hw, rfl⟩, (hinc w hw v (hVpSub i hv)).mpr hwv⟩
      rw [hfilt, Finset.card_image_of_injOn (hψinj.mono (Finset.filter_subset _ W')), hScard]
      exact hDeg i v hv
    have hlt := hN S (hScard.symm ▸ hVN) h5aff Sp hSpSub hSpDisj
      (fun i => by rw [hSpCard i, hScard]; exact hVpCard i) L' hL'prop hL'deg
    rw [hLcard, hScard] at hlt
    exact hlt

end OMA.R_Erdos101_erdos_101_R9_H2_R1_H2_R3
