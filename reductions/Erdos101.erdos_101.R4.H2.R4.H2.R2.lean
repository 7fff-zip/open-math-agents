import OMAReductions.R_Erdos101_erdos_101_R4_H2_R4
import Mathlib

-- Reduction Erdos101.erdos_101.R4.H2.R4.H2.R2 of step Erdos101.erdos_101.R4.H2.R4.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/16 Density Closure for Both η and c and Iterative Rainbow Peeling on the Dyadic Bucket Core

Reduces `Erdos101.erdos_101.R4.H2.R4.H2` (sparsity of dyadic `D`-near-regular four-partite rainbow
four-point-line configurations `(V, V0, V1, V2, V3, B0, A, D)`) by proving unconditionally:

1. **All six pairwise part-product caps (`rainbow_card_le_mul_parts`)**: because two distinct
   points determine a unique line (`OMA.R_Erdos101_erdos_101_R4.line_through`), every pair of
   disjoint parts satisfies `|A| ≤ |X| * |Y|`.
2. **Sharp universal `1 / 16` density closure (`rainbow_sixteen_mul_le`)**: summing all six
   pairwise caps with `|V0| + |V1| + |V2| + |V3| ≤ |V|` and the variance identity gives
   `16 * |A| ≤ |V|^2`, unconditionally closing every `1 / 16 < η` with `N = 1`.
3. **Exact dyadic bucket line counting (`bucket_lines_card_eq_sum`)**: letting
   `A0 = {L ∈ A | ∃ p ∈ B0, p ∈ L}`, unique intersection of each `L ∈ A` with `V0` gives
   `|A0| = ∑ p ∈ B0, deg_A(p) ≥ |B0| * D ≥ c * |V|^2`, which together with
   `16 * |A0| ≤ 16 * |A| ≤ |V|^2` also unconditionally closes every `1 / 16 < c` with `N = 1`.

For `0 < η ≤ 1 / 16` and `0 < c ≤ 1 / 16`, this splits the remaining regime into:
- `H1`: iterative 4-partite rainbow minimum-degree peeling on `(B0, V1, V2, V3; A0)` (`c ↦ c / 4`),
  extracting `U0 ⊆ B0, U1 ⊆ V1, U2 ⊆ V2, U3 ⊆ V3` and `A' ⊆ A0` with `(c / 4) * |V|^2 ≤ |A'|`,
  `(c / 4) * |V| ≤ |Ui|`, and minimum `A'`-degree `(c / 4) * |V|` on every part;
- `H2`: sparsity of strictly minimum-degree, dyadically upper-bounded (`deg_{A'}(p) < 2 * D` on
  `U0`) four-partite rainbow four-point-line cores.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Iterative 4-partite rainbow minimum-degree peeling: from pairwise disjoint subsets
`W0, W1, W2, W3 ⊆ V` and a family `A0` of four-point lines of `V` each hitting every `Wi` in a
unique point with `c * |V|^2 ≤ |A0|` (`0 < c ≤ 1 / 16`), extract `Ui ⊆ Wi` and `A' ⊆ A0` with
exact 1-point traces on each `Ui`, `(c / 4) * |V|^2 ≤ |A'|`, `(c / 4) * |V| ≤ |Ui|`, and
minimum `A'`-degree `(c / 4) * |V|` on every part. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → c ≤ 1 / 16 →
    ∀ (V W0 W1 W2 W3 : Finset ℝ²) (A0 : Finset (AffineSubspace ℝ ℝ²)),
      W0 ⊆ V → W1 ⊆ V → W2 ⊆ V → W3 ⊆ V →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      (∀ L ∈ A0, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (W0.filter (fun p => p ∈ L)).card = 1 ∧
        (W1.filter (fun p => p ∈ L)).card = 1 ∧
        (W2.filter (fun p => p ∈ L)).card = 1 ∧
        (W3.filter (fun p => p ∈ L)).card = 1) →
      c * (V.card : ℝ) ^ 2 ≤ (A0.card : ℝ) →
      ∃ (U0 U1 U2 U3 : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)),
        U0 ⊆ W0 ∧ U1 ⊆ W1 ∧ U2 ⊆ W2 ∧ U3 ⊆ W3 ∧ A' ⊆ A0 ∧
        (∀ L ∈ A',
          (U0.filter (fun p => p ∈ L)).card = 1 ∧
          (U1.filter (fun p => p ∈ L)).card = 1 ∧
          (U2.filter (fun p => p ∈ L)).card = 1 ∧
          (U3.filter (fun p => p ∈ L)).card = 1) ∧
        (c / 4) * (V.card : ℝ) ^ 2 ≤ (A'.card : ℝ) ∧
        (c / 4) * (V.card : ℝ) ≤ (U0.card : ℝ) ∧ (c / 4) * (V.card : ℝ) ≤ (U1.card : ℝ) ∧
        (c / 4) * (V.card : ℝ) ≤ (U2.card : ℝ) ∧ (c / 4) * (V.card : ℝ) ≤ (U3.card : ℝ) ∧
        (∀ p ∈ U0, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) ∧
        (∀ p ∈ U1, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) ∧
        (∀ p ∈ U2, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) ∧
        (∀ p ∈ U3, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ))

/-- Sparsity of strictly minimum-degree, dyadically `U0`-bounded four-partite rainbow
four-point-line cores `(V, U0, U1, U2, U3, A', D)` for `0 < η ≤ 1 / 16` and `0 < c ≤ 1 / 16`. -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → η ≤ 1 / 16 → 0 < c → c ≤ 1 / 16 → ∃ N : ℕ,
    ∀ (V U0 U1 U2 U3 : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      U0 ⊆ V → U1 ⊆ V → U2 ⊆ V → U3 ⊆ V →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      (c / 4) * (V.card : ℝ) ≤ (U0.card : ℝ) → (c / 4) * (V.card : ℝ) ≤ (U1.card : ℝ) →
      (c / 4) * (V.card : ℝ) ≤ (U2.card : ℝ) → (c / 4) * (V.card : ℝ) ≤ (U3.card : ℝ) →
      η * (V.card : ℝ) ≤ (D : ℝ) → D ≤ V.card →
      (∀ L ∈ A', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (U0.filter (fun p => p ∈ L)).card = 1 ∧
        (U1.filter (fun p => p ∈ L)).card = 1 ∧
        (U2.filter (fun p => p ∈ L)).card = 1 ∧
        (U3.filter (fun p => p ∈ L)).card = 1) →
      (∀ p ∈ U0, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) ∧
        (A'.filter (fun L => p ∈ L)).card < 2 * D) →
      (∀ p ∈ U1, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ p ∈ U2, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) →
      (∀ p ∈ U3, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ)) →
      (A'.card : ℝ) < (c / 4) * (V.card : ℝ) ^ 2

/-- Pairwise part-product cap for rainbow four-point lines: `|A| ≤ |X| * |Y|`. -/
theorem rainbow_card_le_mul_parts {V X Y : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hdXY : Disjoint X Y)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (X.filter (fun p => p ∈ L)).card = 1 ∧ (Y.filter (fun p => p ∈ L)).card = 1) :
    A.card ≤ X.card * Y.card := by
  have hexX : ∀ L ∈ A, ∃ p ∈ X, p ∈ L := fun L hL => by
    have hpos : 0 < (X.filter (fun p => p ∈ L)).card := by rw [(hA L hL).2.1]; decide
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    exact ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
  have hexY : ∀ L ∈ A, ∃ q ∈ Y, q ∈ L := fun L hL => by
    have hpos : 0 < (Y.filter (fun q => q ∈ L)).card := by rw [(hA L hL).2.2]; decide
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
    exact ⟨q, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
  let fx : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ A then (hexX L h).choose else 0
  let fy : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ A then (hexY L h).choose else 0
  let f : AffineSubspace ℝ ℝ² → ℝ² × ℝ² := fun L => (fx L, fy L)
  have hmem : A.image f ⊆ X ×ˢ Y := by
    intro pq hpq
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp hpq
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · simp only [f, fx, dif_pos hLA]; exact (hexX L hLA).choose_spec.1
    · simp only [f, fy, dif_pos hLA]; exact (hexY L hLA).choose_spec.1
  have hinj : Set.InjOn f (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have hL1' : L1 ∈ A := Finset.mem_coe.mp hL1
    have hL2' : L2 ∈ A := Finset.mem_coe.mp hL2
    have hx : fx L1 = fx L2 := congrArg Prod.fst heq
    have hy : fy L1 = fy L2 := congrArg Prod.snd heq
    simp only [fx, dif_pos hL1', dif_pos hL2'] at hx
    simp only [fy, dif_pos hL1', dif_pos hL2'] at hy
    set p := (hexX L1 hL1').choose
    set q := (hexY L1 hL1').choose
    have hpX : p ∈ X := (hexX L1 hL1').choose_spec.1
    have hqY : q ∈ Y := (hexY L1 hL1').choose_spec.1
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp hdXY hpX (h ▸ hqY)
    have hp1 : p ∈ L1 := (hexX L1 hL1').choose_spec.2
    have hq1 : q ∈ L1 := (hexY L1 hL1').choose_spec.2
    have hp2 : p ∈ L2 := by rw [hx]; exact (hexX L2 hL2').choose_spec.2
    have hq2 : q ∈ L2 := by rw [hy]; exact (hexY L2 hL2').choose_spec.2
    have e1 := OMA.R_Erdos101_erdos_101_R4.line_through (hA L1 hL1').1 hp1 hq1 hpq
    have e2 := OMA.R_Erdos101_erdos_101_R4.line_through (hA L2 hL2').1 hp2 hq2 hpq
    exact e1.symm.trans e2
  calc
    A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (X ×ˢ Y).card := Finset.card_le_card hmem
    _ = X.card * Y.card := Finset.card_product X Y

/-- Sharp universal density cap: `16 * |A| ≤ |V|^2` for any 4-partite rainbow family `A`. -/
theorem rainbow_sixteen_mul_le {V V0 V1 V2 V3 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hV0 : V0 ⊆ V) (hV1 : V1 ⊆ V) (hV2 : V2 ⊆ V) (hV3 : V3 ⊆ V)
    (hd01 : Disjoint V0 V1) (hd02 : Disjoint V0 V2) (hd03 : Disjoint V0 V3)
    (hd12 : Disjoint V1 V2) (hd13 : Disjoint V1 V3) (hd23 : Disjoint V2 V3)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      (V0.filter (fun p => p ∈ L)).card = 1 ∧
      (V1.filter (fun p => p ∈ L)).card = 1 ∧
      (V2.filter (fun p => p ∈ L)).card = 1 ∧
      (V3.filter (fun p => p ∈ L)).card = 1) :
    16 * A.card ≤ V.card ^ 2 := by
  have h01 : A.card ≤ V0.card * V1.card :=
    rainbow_card_le_mul_parts hd01 fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.1⟩
  have h02 : A.card ≤ V0.card * V2.card :=
    rainbow_card_le_mul_parts hd02 fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.2.1⟩
  have h03 : A.card ≤ V0.card * V3.card :=
    rainbow_card_le_mul_parts hd03 fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.2.2⟩
  have h12 : A.card ≤ V1.card * V2.card :=
    rainbow_card_le_mul_parts hd12 fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1, (hA L hL).2.2.2.1⟩
  have h13 : A.card ≤ V1.card * V3.card :=
    rainbow_card_le_mul_parts hd13 fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1, (hA L hL).2.2.2.2⟩
  have h23 : A.card ≤ V2.card * V3.card :=
    rainbow_card_le_mul_parts hd23 fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.1, (hA L hL).2.2.2.2⟩
  have h012 : Disjoint (V0 ∪ V1) V2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have h0123 : Disjoint (V0 ∪ V1 ∪ V2) V3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hsum_le : V0.card + V1.card + V2.card + V3.card ≤ V.card := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint h012,
      ← Finset.card_union_of_disjoint h0123]
    exact Finset.card_le_card
      (Finset.union_subset (Finset.union_subset (Finset.union_subset hV0 hV1) hV2) hV3)
  zify at h01 h02 h03 h12 h13 h23 hsum_le ⊢
  nlinarith [sq_nonneg ((V0.card : ℤ) - (V1.card : ℤ)),
    sq_nonneg ((V0.card : ℤ) - (V2.card : ℤ)),
    sq_nonneg ((V0.card : ℤ) - (V3.card : ℤ)),
    sq_nonneg ((V1.card : ℤ) - (V2.card : ℤ)),
    sq_nonneg ((V1.card : ℤ) - (V3.card : ℤ)),
    sq_nonneg ((V2.card : ℤ) - (V3.card : ℤ))]

/-- Exact bucket line count: `|A0| = ∑ p ∈ B0, deg_A(p)` when every `L ∈ A` hits `V0` uniquely. -/
theorem bucket_lines_card_eq_sum {V0 B0 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hB0 : B0 ⊆ V0)
    (hV0_1 : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1) :
    (A.filter (fun L => ∃ p ∈ B0, p ∈ L)).card =
      ∑ p ∈ B0, (A.filter (fun L => p ∈ L)).card := by
  set A0 := A.filter (fun L => ∃ p ∈ B0, p ∈ L)
  have hB0_1 : ∀ L ∈ A0, (B0.filter (fun p => p ∈ L)).card = 1 := by
    intro L hL
    obtain ⟨hLA, p0, hp0, hp0L⟩ := Finset.mem_filter.mp hL
    have hge1 : 1 ≤ (B0.filter (fun p => p ∈ L)).card :=
      Finset.card_pos.mpr ⟨p0, Finset.mem_filter.mpr ⟨hp0, hp0L⟩⟩
    have hle1 : (B0.filter (fun p => p ∈ L)).card ≤ 1 := by
      calc
        (B0.filter (fun p => p ∈ L)).card ≤ (V0.filter (fun p => p ∈ L)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hB0)
        _ = 1 := hV0_1 L hLA
    omega
  have hsame : ∀ p ∈ B0, A0.filter (fun L => p ∈ L) = A.filter (fun L => p ∈ L) := by
    intro p hp
    ext L; simp only [A0, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hLA, _⟩, hpL⟩; exact ⟨hLA, hpL⟩
    · rintro ⟨hLA, hpL⟩; exact ⟨⟨hLA, p, hp, hpL⟩, hpL⟩
  calc
    A0.card = ∑ _L ∈ A0, 1 := by simp
    _ = ∑ L ∈ A0, (B0.filter (fun p => p ∈ L)).card :=
      Finset.sum_congr rfl fun L hL => (hB0_1 L hL).symm
    _ = ∑ p ∈ B0, (A0.filter (fun L => p ∈ L)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ p ∈ B0, (A.filter (fun L => p ∈ L)).card :=
      Finset.sum_congr rfl fun p hp => by rw [hsame p hp]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R4.H2 := by
  intro h1 h2 η c hη hc
  by_cases hbig_eta : 1 / 16 < η
  · refine ⟨1, fun V V0 V1 V2 V3 B0 A D hN _ hV0 hV1 hV2 hV3 _
        hd01 hd02 hd03 hd12 hd13 hd23 _ _ _ _ hA _ _ _ _ _ _ _ _ _ _ => ?_⟩
    have h16 := rainbow_sixteen_mul_le hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23 hA
    have h16R : (16 : ℝ) * (A.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast h16
    have hV1' : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hN
    have hV2 : (0 : ℝ) < (V.card : ℝ) ^ 2 := by nlinarith
    nlinarith
  · have hη16 : η ≤ 1 / 16 := not_lt.mp hbig_eta
    by_cases hbig_c : 1 / 16 < c
    · refine ⟨1, fun V V0 V1 V2 V3 B0 A D hN _ hV0 hV1 hV2 hV3 hB0
          hd01 hd02 hd03 hd12 hd13 hd23 _ _ _ _ hA _ _ _ _ _ _ _ _ hBD hBdeg => ?_⟩
      set A0 := A.filter (fun L => ∃ p ∈ B0, p ∈ L)
      have hA0_eq : A0.card = ∑ p ∈ B0, (A.filter (fun L => p ∈ L)).card :=
        bucket_lines_card_eq_sum hB0 fun L hL => (hA L hL).2.1
      have hA0_ge_nat : B0.card * D ≤ A0.card := by
        rw [hA0_eq]
        calc
          B0.card * D = ∑ _p ∈ B0, D := by simp
          _ ≤ ∑ p ∈ B0, (A.filter (fun L => p ∈ L)).card :=
            Finset.sum_le_sum fun p hp => (hBdeg p hp).1
      have hA0_ge : c * (V.card : ℝ) ^ 2 ≤ (A0.card : ℝ) := by
        have hR : (B0.card : ℝ) * (D : ℝ) ≤ (A0.card : ℝ) := by exact_mod_cast hA0_ge_nat
        exact hBD.trans hR
      have h16 := rainbow_sixteen_mul_le hV0 hV1 hV2 hV3 hd01 hd02 hd03 hd12 hd13 hd23 hA
      have hA0_le : A0.card ≤ A.card := Finset.card_le_card (Finset.filter_subset _ A)
      have h16A0 : (16 : ℝ) * (A0.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
        exact_mod_cast (Nat.mul_le_mul_left 16 hA0_le).trans h16
      have hV1' : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hN
      have hV2 : (0 : ℝ) < (V.card : ℝ) ^ 2 := by nlinarith
      nlinarith
    · have hc16 : c ≤ 1 / 16 := not_lt.mp hbig_c
      obtain ⟨N2, hN2⟩ := h2 η c hη hη16 hc hc16
      refine ⟨N2, fun V V0 V1 V2 V3 B0 A D hN h5 hV0 hV1 hV2 hV3 hB0
          hd01 hd02 hd03 hd12 hd13 hd23 _ _ _ _ hA _ _ _ _ hDlo hDV1 _ _ hBD hBdeg => ?_⟩
      set A0 := A.filter (fun L => ∃ p ∈ B0, p ∈ L)
      have hA0_sub : A0 ⊆ A := Finset.filter_subset _ A
      have hA0_eq : A0.card = ∑ p ∈ B0, (A.filter (fun L => p ∈ L)).card :=
        bucket_lines_card_eq_sum hB0 fun L hL => (hA L hL).2.1
      have hA0_ge_nat : B0.card * D ≤ A0.card := by
        rw [hA0_eq]
        calc
          B0.card * D = ∑ _p ∈ B0, D := by simp
          _ ≤ ∑ p ∈ B0, (A.filter (fun L => p ∈ L)).card :=
            Finset.sum_le_sum fun p hp => (hBdeg p hp).1
      have hA0_ge : c * (V.card : ℝ) ^ 2 ≤ (A0.card : ℝ) := by
        have hR : (B0.card : ℝ) * (D : ℝ) ≤ (A0.card : ℝ) := by exact_mod_cast hA0_ge_nat
        exact hBD.trans hR
      have hA0_prop : ∀ L ∈ A0, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          (B0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1 := by
        intro L hL
        obtain ⟨hLA, p0, hp0, hp0L⟩ := Finset.mem_filter.mp hL
        have hAL := hA L hLA
        have hB1 : (B0.filter (fun p => p ∈ L)).card = 1 := by
          have hge1 : 1 ≤ (B0.filter (fun p => p ∈ L)).card :=
            Finset.card_pos.mpr ⟨p0, Finset.mem_filter.mpr ⟨hp0, hp0L⟩⟩
          have hle1 : (B0.filter (fun p => p ∈ L)).card ≤ 1 := by
            calc
              (B0.filter (fun p => p ∈ L)).card ≤ (V0.filter (fun p => p ∈ L)).card :=
                Finset.card_le_card (Finset.filter_subset_filter _ hB0)
              _ = 1 := hAL.2.1
          omega
        exact ⟨hAL.1, hB1, hAL.2.2.1, hAL.2.2.2.1, hAL.2.2.2.2⟩
      obtain ⟨U0, U1, U2, U3, A', hU0, hU1, hU2, hU3, hA'sub, hA'1, hA'card,
          hU0c, hU1c, hU2c, hU3c, hd0, hd1, hd2, hd3⟩ :=
        h1 c hc hc16 V B0 V1 V2 V3 A0
          (hB0.trans hV0) hV1 hV2 hV3
          (Disjoint.mono_left hB0 hd01) (Disjoint.mono_left hB0 hd02) (Disjoint.mono_left hB0 hd03)
          hd12 hd13 hd23 hA0_prop hA0_ge
      have hDV : D ≤ V.card := hDV1.trans (Finset.card_le_card hV1)
      have hU0_deg : ∀ p ∈ U0, (c / 4) * (V.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) ∧
          (A'.filter (fun L => p ∈ L)).card < 2 * D := by
        intro p hp
        refine ⟨hd0 p hp, ?_⟩
        have hle : (A'.filter (fun L => p ∈ L)).card ≤ (A.filter (fun L => p ∈ L)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (hA'sub.trans hA0_sub))
        exact lt_of_le_of_lt hle (hBdeg p (hU0 hp)).2
      have hlt := hN2 V U0 U1 U2 U3 A' D hN h5
        (hU0.trans (hB0.trans hV0)) (hU1.trans hV1) (hU2.trans hV2) (hU3.trans hV3)
        (Disjoint.mono (hU0.trans hB0) hU1 hd01) (Disjoint.mono (hU0.trans hB0) hU2 hd02)
        (Disjoint.mono (hU0.trans hB0) hU3 hd03) (Disjoint.mono hU1 hU2 hd12)
        (Disjoint.mono hU1 hU3 hd13) (Disjoint.mono hU2 hU3 hd23)
        hU0c hU1c hU2c hU3c hDlo hDV
        (fun L hL => ⟨(hA L (hA0_sub (hA'sub hL))).1, hA'1 L hL⟩)
        hU0_deg hd1 hd2 hd3
      linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R4_H2_R2
