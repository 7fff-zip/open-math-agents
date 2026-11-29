import OMAReductions.R_Erdos101_erdos_101_R7_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R7.H2.R2.H2.R3 of step Erdos101.erdos_101.R7.H2.R2.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/12 Pair-Packing Closure and Four-Partite Rainbow Partition for Canonical Oblique Cores

Reduces `Erdos101.erdos_101.R7.H2.R2.H2` (canonical four-direction parallel-grid and oblique
minimum-degree core sparsity for `lam ∉ {0, -1}`) by proving unconditionally:

1. **Sharp universal `1 / 12` pair-packing closure (`four_line_pair_packing`)**: each oblique
   four-point line `L ∈ Lob` covers `12` ordered distinct pairs in `W.offDiag`, and distinct
   lines have disjoint pair sets, yielding `12 * |Lob| ≤ |W| * (|W| - 1)`. Taking
   `N = max 1 (Nat.ceil (1 / δ))` guarantees `1 ≤ |W|`, unconditionally closing every `1 / 12 ≤ δ`.
2. **Sharp rainbow part-product cap (`rainbow_sixteen_mul_le`)**: any 4-partite rainbow subfamily
   `Lob' ⊆ Lob` on pairwise disjoint `W0, W1, W2, W3` partitioning `W` satisfies
   `16 * |Lob'| ≤ |W|^2`.

For `0 < δ < 1 / 12`, this splits the remaining sub-`1/12` regime into:
- `H1`: 4-coloring rainbow partition extraction on `(W, Lob)`, yielding a 4-partition
  `W0, W1, W2, W3` of `W` and `Lob' ⊆ Lob` with `(δ / 256) * |W|^2 ≤ |Lob'|` whose lines each
  hit every `Wi` in a unique point;
- `H2`: sparsity of 4-partite rainbow strictly oblique four-point-line systems
  `(W0, W1, W2, W3; Lob')` inside canonical four-direction parallel-grid configurations
  (`0 < δ < 1 / 12`).
-/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Four-partite rainbow partition extraction for four-point lines: given `W : Finset ℝ²` and a
family `Lob` of four-point lines of `W` with `δ * |W|^2 ≤ |Lob|` (`0 < δ < 1 / 12`), extract a
4-partition `W0, W1, W2, W3` of `W` and a rainbow subfamily `Lob' ⊆ Lob` with
`(δ / 256) * |W|^2 ≤ |Lob'|` such that every `L ∈ Lob'` hits each `Wi` in a unique point. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 12 →
    ∀ (W : Finset ℝ²) (Lob : Finset (AffineSubspace ℝ ℝ²)),
      (∀ L ∈ Lob, L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
      δ * (W.card : ℝ) ^ 2 ≤ (Lob.card : ℝ) →
      ∃ (W0 W1 W2 W3 : Finset ℝ²) (Lob' : Finset (AffineSubspace ℝ ℝ²)),
        W0 ∪ W1 ∪ W2 ∪ W3 = W ∧
        Disjoint W0 W1 ∧ Disjoint W0 W2 ∧ Disjoint W0 W3 ∧
        Disjoint W1 W2 ∧ Disjoint W1 W3 ∧ Disjoint W2 W3 ∧
        Lob' ⊆ Lob ∧
        (δ / 256) * (W.card : ℝ) ^ 2 ≤ (Lob'.card : ℝ) ∧
        ∀ L ∈ Lob',
          (W0.filter (fun p => p ∈ L)).card = 1 ∧
          (W1.filter (fun p => p ∈ L)).card = 1 ∧
          (W2.filter (fun p => p ∈ L)).card = 1 ∧
          (W3.filter (fun p => p ∈ L)).card = 1

/-- Sparsity of 4-partite rainbow strictly oblique four-point-line systems `(W0, W1, W2, W3; Lob')`
inside canonical four-direction parallel-grid configurations (`0 < δ < 1 / 12`). -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 12 → ∃ N : ℕ,
    ∀ U W W0 W1 W2 W3 : Finset ℝ², N ≤ U.card → W ⊆ U → NonCollinearFor 5 (U : Set ℝ²) →
      W0 ∪ W1 ∪ W2 ∪ W3 = W →
      Disjoint W0 W1 → Disjoint W0 W2 → Disjoint W0 W3 →
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      δ * (U.card : ℝ) ≤ W.card →
      ∀ lam : ℝ, lam ≠ 0 → lam ≠ -1 →
        (∃ A : Finset ℝ, δ * (U.card : ℝ) ≤ A.card ∧
          ∀ a ∈ A, 3 ≤ (U.filter (fun p => p 0 = a)).card) →
        (∃ B : Finset ℝ, δ * (U.card : ℝ) ≤ B.card ∧
          ∀ b ∈ B, 3 ≤ (U.filter (fun p => p 1 = b)).card) →
        (∃ S : Finset ℝ, δ * (U.card : ℝ) ≤ S.card ∧
          ∀ s ∈ S, 3 ≤ (U.filter (fun p => p 0 + p 1 = s)).card) →
        (∃ D : Finset ℝ, δ * (U.card : ℝ) ≤ D.card ∧
          ∀ d ∈ D, 3 ≤ (U.filter (fun p => p 1 = lam * p 0 + d)).card) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), δ * (W.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (W : Set ℝ²)) →
        ∀ Lob' : Finset (AffineSubspace ℝ ℝ²),
          16 * Lob'.card ≤ W.card ^ 2 →
          (∀ L ∈ Lob', L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
            (W0.filter (fun p => p ∈ L)).card = 1 ∧
            (W1.filter (fun p => p ∈ L)).card = 1 ∧
            (W2.filter (fun p => p ∈ L)).card = 1 ∧
            (W3.filter (fun p => p ∈ L)).card = 1 ∧
            ∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q →
              p 0 ≠ q 0 ∧ p 1 ≠ q 1 ∧ p 0 + p 1 ≠ q 0 + q 1 ∧
              p 1 - lam * p 0 ≠ q 1 - lam * q 0) →
          (Lob'.card : ℝ) < (δ / 256) * (W.card : ℝ) ^ 2

/-- Ordered-pair packing for four-point lines: `12 * |L| ≤ |W| * (|W| - 1)`. -/
theorem four_line_pair_packing {W : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (W : Set ℝ²)) :
    12 * L.card ≤ W.card * (W.card - 1) := by
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun l => (W.filter (fun q => q ∈ l)).offDiag
  have hdisj : (L : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro l1 hl1 l2 hl2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := OMA.R_Erdos101_erdos_101_R7.line_through (hL l1 hl1)
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq
    have e2 := OMA.R_Erdos101_erdos_101_R7.line_through (hL l2 hl2)
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq
    exact hne (e1.symm.trans e2)
  have hsub : L.biUnion P ⊆ W.offDiag := by
    intro pq hpq
    obtain ⟨l, _, hmem⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hmem
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hcardP : ∀ l ∈ L, (P l).card = 12 := by
    intro l hl
    have h4 := OMA.R_Erdos101_erdos_101_R7.four_points (hL l hl)
    simp only [P, Finset.offDiag_card, h4]
  have hoff : W.offDiag.card = W.card * (W.card - 1) := by
    rw [Finset.offDiag_card]
    cases hW : W.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  calc
    12 * L.card = ∑ _l ∈ L, 12 := by simp [mul_comm]
    _ = ∑ l ∈ L, (P l).card := Finset.sum_congr rfl fun l hl => (hcardP l hl).symm
    _ = (L.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.offDiag.card := Finset.card_le_card hsub
    _ = W.card * (W.card - 1) := hoff

lemma rainbow_card_le_mul_parts {W X Y : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hdXY : Disjoint X Y)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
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
    have e1 := OMA.R_Erdos101_erdos_101_R7.line_through (hA L1 hL1').1 hp1 hq1 hpq
    have e2 := OMA.R_Erdos101_erdos_101_R7.line_through (hA L2 hL2').1 hp2 hq2 hpq
    exact e1.symm.trans e2
  calc
    A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (X ×ˢ Y).card := Finset.card_le_card hmem
    _ = X.card * Y.card := Finset.card_product X Y

/-- Sharp universal density cap: `16 * |A| ≤ |W|^2` for any 4-partite rainbow line family. -/
theorem rainbow_sixteen_mul_le {W W0 W1 W2 W3 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hpart : W0 ∪ W1 ∪ W2 ∪ W3 = W)
    (hd01 : Disjoint W0 W1) (hd02 : Disjoint W0 W2) (hd03 : Disjoint W0 W3)
    (hd12 : Disjoint W1 W2) (hd13 : Disjoint W1 W3) (hd23 : Disjoint W2 W3)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧
      (W0.filter (fun p => p ∈ L)).card = 1 ∧
      (W1.filter (fun p => p ∈ L)).card = 1 ∧
      (W2.filter (fun p => p ∈ L)).card = 1 ∧
      (W3.filter (fun p => p ∈ L)).card = 1) :
    16 * A.card ≤ W.card ^ 2 := by
  have h01 := rainbow_card_le_mul_parts hd01 fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.1⟩
  have h02 := rainbow_card_le_mul_parts hd02 fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.2.1⟩
  have h03 := rainbow_card_le_mul_parts hd03 fun L hL => ⟨(hA L hL).1, (hA L hL).2.1, (hA L hL).2.2.2.2⟩
  have h12 := rainbow_card_le_mul_parts hd12 fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1, (hA L hL).2.2.2.1⟩
  have h13 := rainbow_card_le_mul_parts hd13 fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.1, (hA L hL).2.2.2.2⟩
  have h23 := rainbow_card_le_mul_parts hd23 fun L hL => ⟨(hA L hL).1, (hA L hL).2.2.2.1, (hA L hL).2.2.2.2⟩
  have h012 : Disjoint (W0 ∪ W1) W2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have h0123 : Disjoint (W0 ∪ W1 ∪ W2) W3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hsum_eq : W0.card + W1.card + W2.card + W3.card = W.card := by
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint h012,
      ← Finset.card_union_of_disjoint h0123, hpart]
  zify at h01 h02 h03 h12 h13 h23 hsum_eq ⊢
  nlinarith [sq_nonneg ((W0.card : ℤ) - (W1.card : ℤ)),
    sq_nonneg ((W0.card : ℤ) - (W2.card : ℤ)),
    sq_nonneg ((W0.card : ℤ) - (W3.card : ℤ)),
    sq_nonneg ((W1.card : ℤ) - (W2.card : ℤ)),
    sq_nonneg ((W1.card : ℤ) - (W3.card : ℤ)),
    sq_nonneg ((W2.card : ℤ) - (W3.card : ℤ))]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R2.H2 := by
  intro h1 h2 δ hδ
  by_cases hbig : 1 / 12 ≤ δ
  · refine ⟨max 1 (Nat.ceil (1 / δ)), fun U W hN _ _ hWcard _ _ _ _ _ _ _ _ Lob hLob => ?_⟩
    have hUge : (1 / δ : ℝ) ≤ (U.card : ℝ) :=
      (Nat.le_ceil (1 / δ)).trans (by exact_mod_cast ((le_max_right 1 _).trans hN))
    have h1le : (1 : ℝ) ≤ (W.card : ℝ) := by
      have hmul : (1 : ℝ) ≤ (U.card : ℝ) * δ := (div_le_iff₀ hδ).mp hUge
      linarith
    have hWpos : 1 ≤ W.card := by exact_mod_cast h1le
    have h12 := four_line_pair_packing (fun L hL => (hLob L hL).1)
    have hltN : W.card * (W.card - 1) < W.card * W.card := by
      cases hW : W.card with
      | zero => omega
      | succ k => exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h12_lt : 12 * Lob.card < W.card ^ 2 := by
      have hsq : W.card ^ 2 = W.card * W.card := sq W.card
      omega
    have h12R : (12 : ℝ) * (Lob.card : ℝ) < (W.card : ℝ) ^ 2 := by exact_mod_cast h12_lt
    have hW2_nn : (0 : ℝ) ≤ (W.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · have hlt12 : δ < 1 / 12 := not_le.mp hbig
    obtain ⟨N2, hN2⟩ := h2 δ hδ hlt12
    refine ⟨N2, fun U W hN hWU h5 hWcard lam hlam0 hlam1 hA hB hS hD hstars Lob hLob => ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨W0, W1, W2, W3, Lob', hpart, hd01, hd02, hd03, hd12, hd13, hd23,
        hLob'sub, hLob'card, hLob'fib⟩ :=
      h1 δ hδ hlt12 W Lob (fun L hL => (hLob L hL).1) hge
    have h16 := rainbow_sixteen_mul_le hpart hd01 hd02 hd03 hd12 hd13 hd23
      (fun L hL => ⟨(hLob L (hLob'sub hL)).1, hLob'fib L hL⟩)
    have hlt := hN2 U W W0 W1 W2 W3 hN hWU h5 hpart
      hd01 hd02 hd03 hd12 hd13 hd23 hWcard lam hlam0 hlam1 hA hB hS hD hstars Lob' h16
      (fun L hL => by
        obtain ⟨hL4, hob⟩ := hLob L (hLob'sub hL)
        obtain ⟨f0, f1, f2, f3⟩ := hLob'fib L hL
        exact ⟨hL4, f0, f1, f2, f3, hob⟩)
    linarith

end OMA.R_Erdos101_erdos_101_R7_H2_R2_H2_R3
