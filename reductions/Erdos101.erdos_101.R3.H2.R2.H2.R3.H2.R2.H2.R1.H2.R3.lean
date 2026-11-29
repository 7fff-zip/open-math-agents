import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1
import Mathlib

/-!
# Four separated projection bands for anchor-avoiding four-point lines

The first input is a finite rank partition with a quadratic collision budget.
The second input is sparsity solely for lines traversing four globally ordered
bands in one common projection. A line repeating a bin is charged to an ordered
pair from that bin. All other lines determine a four-element set of bin labels.
The pigeonhole argument below keeps one such set for an entire dense subfamily.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3

open EuclideanGeometry Finset
open scoped Classical

/-- A balanced partition by rank in a planar projection, with a sum-of-squares budget. -/
def H1 : Prop :=
  ∀ s : ℕ, 8 ≤ s → ∃ N : ℕ, ∀ T : Finset ℝ², N ≤ T.card →
    ∃ a : ℝ, ∃ f : ℝ² → ℕ, (∀ p ∈ T, f p < 32 * s) ∧
      (∀ p ∈ T, ∀ q ∈ T, f p < f q → p 0 + a * p 1 < q 0 + a * q 1) ∧
      4 * s * (∑ i ∈ Finset.range (32 * s), (T.filter (fun p => f p = i)).card ^ 2) ≤ T.card ^ 2

/-- Uniform sparsity after fixing four separated point bands traversed by every line. -/
def H2 : Prop :=
  ∀ s C d : ℕ, 8 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ (a : ℝ) (I : Finset ℕ) (U : ℕ → Finset ℝ²), I.card = 4 →
      (∀ i ∈ I, U i ⊆ T) →
      (∀ i ∈ I, ∀ j ∈ I, i < j → ∀ p ∈ U i, ∀ q ∈ U j,
        p 0 + a * p 1 < q 0 + a * q 1) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ b ∈ B, b ∉ L) ∧
        ∀ i ∈ I, ∃ p ∈ U i, p ∈ L) →
      d * A.card < T.card ^ 2

lemma collision_single_bin {T U : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (ha : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hu : ∀ L ∈ A, 2 ≤ (U.filter (fun p => p ∈ L)).card) :
    A.card ≤ U.card ^ 2 := by
  classical
  let join : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun z => line[ℝ, z.1, z.2]
  have hsub : A ⊆ (U ×ˢ U).image join := by
    intro L hL
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (hu L hL)
    obtain ⟨a, _, b, _, _, rfl⟩ := (ha L hL).1
    refine Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr
      ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩, ?_⟩
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hp).2
      (Finset.mem_filter.mp hq).2 hpq
  calc
    A.card ≤ ((U ×ˢ U).image join).card := Finset.card_le_card hsub
    _ ≤ (U ×ˢ U).card := Finset.card_image_le
    _ = U.card ^ 2 := by simp [pow_two]

lemma collision_bins {ι : Type*} {I : Finset ι} {T : Finset ℝ²} {U : ι → Finset ℝ²}
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (ha : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hu : ∀ L ∈ A, ∃ i ∈ I, 2 ≤ ((U i).filter (fun p => p ∈ L)).card) :
    A.card ≤ ∑ i ∈ I, (U i).card ^ 2 := by
  classical
  let G := fun i => A.filter (fun L => 2 ≤ ((U i).filter (fun p => p ∈ L)).card)
  have hsub : A ⊆ I.biUnion G := by
    intro L hL
    obtain ⟨i, hi, h⟩ := hu L hL
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hL,h⟩⟩
  calc
    A.card ≤ (I.biUnion G).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ I, (G i).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun i _ => collision_single_bin
      (fun L hL => ha L (Finset.mem_filter.mp hL).1)
      (fun L hL => (Finset.mem_filter.mp hL).2)

lemma four_labels {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    {f : ℝ² → ℕ} {k : ℕ} (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hf : ∀ p ∈ T, f p < k)
    (h : ∀ i ∈ Finset.range k, ¬ 2 ≤ ((T.filter (fun p => f p = i)).filter
      (fun p => p ∈ L)).card) :
    ((T.filter (fun p => p ∈ L)).image f).card = 4 := by
  classical
  have hinj : Set.InjOn f (T.filter fun p => p ∈ L) := by
    intro p hp q hq heq
    obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hq
    by_contra hne
    apply h (f p) (Finset.mem_range.mpr (hf p hpT))
    apply Finset.one_lt_card.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpT, rfl⟩, hpL⟩,
      q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hqT, heq.symm⟩, hqL⟩, hne⟩
  rw [Finset.card_image_of_injOn hinj]
  have hset : (T.filter (fun p => p ∈ L) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  simpa only [← hset, Set.ncard_coe_finset] using hL.2


lemma largest_fiber {α β : Type*} [DecidableEq β] {X : Finset α} {Y : Finset β}
    {f : α → β} (hne : X.Nonempty) (hf : ∀ x ∈ X, f x ∈ Y) :
    ∃ y ∈ Y, X.card ≤ Y.card * (X.filter (fun x => f x = y)).card := by
  classical
  obtain ⟨x, hx⟩ := hne
  let F (y : β) := X.filter (fun z => f z = y)
  obtain ⟨y, hy, hm⟩ := Y.exists_max_image (fun v => (F v).card) ⟨f x, hf x hx⟩
  refine ⟨y, hy, ?_⟩
  have hsub : X ⊆ Y.biUnion F := by
    intro z hz
    exact mem_biUnion.mpr ⟨f z, hf z hz, mem_filter.mpr ⟨hz, rfl⟩⟩
  calc
    X.card ≤ (Y.biUnion F).card := card_le_card hsub
    _ ≤ ∑ v ∈ Y, (F v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ Y, (F y).card := sum_le_sum fun v hv => hm v hv
    _ = _ := by simp [F]


theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1.H2 := by
  classical
  intro h1 h2 s C hs
  let k := 32 * s
  let d := 4 * s * k ^ 4
  obtain ⟨N1, hbins⟩ := h1 s hs
  obtain ⟨N2, hcell⟩ := h2 s C d hs
  refine ⟨max 1 (max N1 N2), ?_⟩
  intro T B hN hnc hBT hbudget hcover hexp A hA
  have hn : 0 < T.card := by omega
  obtain ⟨a, f, hf, hord, hsq⟩ := hbins T (by omega)
  let U (i : ℕ) := T.filter (fun p => f p = i)
  let D := A.filter (fun L => ∃ i ∈ range k, 2 ≤ ((U i).filter (fun p => p ∈ L)).card)
  let G := A \ D
  have hbad : D.card ≤ ∑ i ∈ range k, (U i).card ^ 2 := by
    apply collision_bins (T := T)
    · intro L hL
      exact (hA L (mem_filter.mp hL).1).1
    · intro L hL
      exact (mem_filter.mp hL).2
  have hD : D ⊆ A := filter_subset _ _
  have hpart : G.card + D.card = A.card := by
    dsimp [G]
    exact card_sdiff_add_card_eq_card hD
  by_contra! hlarge
  have hbad' : 4 * s * D.card ≤ T.card ^ 2 :=
    (Nat.mul_le_mul_left _ hbad).trans hsq
  have hgood : T.card ^ 2 ≤ 4 * s * G.card := by nlinarith only [hlarge, hbad', congrArg (fun n => 4*s*n) hpart]
  have hG : G.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    have hzero : G.card = 0 := by omega
    rw [hzero, Nat.mul_zero] at hgood
    have := Nat.pow_pos hn (n := 2)
    omega
  let labels (L : AffineSubspace ℝ ℝ²) := (T.filter (fun p => p ∈ L)).image f
  let cells := (range k).powersetCard 4
  have hlabels : ∀ L ∈ G, labels L ∈ cells := by
    intro L hL
    obtain ⟨hLA, hLD⟩ := mem_sdiff.mp hL
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (hf p (mem_filter.mp hp).1)
    · apply four_labels (hA L hLA).1 hf
      intro i hi hcoll
      exact hLD (mem_filter.mpr ⟨hLA, i, hi, hcoll⟩)
  obtain ⟨I, hI, hmass⟩ := largest_fiber hG hlabels
  let F := G.filter (fun L => labels L = I)
  have hcount : cells.card ≤ k ^ 4 := by
    simpa [cells] using (Nat.choose_le_pow k 4)
  have hupper : d * F.card < T.card ^ 2 := by
    apply hcell T B (by omega) hnc hBT hbudget hcover hexp a I U (mem_powersetCard.mp hI).2
    · exact fun i _ => filter_subset _ _
    · intro i hi j hj hij p hp q hq
      obtain ⟨hpT, hpE⟩ := mem_filter.mp hp
      obtain ⟨hqT, hqE⟩ := mem_filter.mp hq
      apply hord p hpT q hqT
      simpa [hpE, hqE] using hij
    · intro L hL
      obtain ⟨hLG, hLI⟩ := mem_filter.mp hL
      obtain ⟨hfour, hb⟩ := hA L (mem_sdiff.mp hLG).1
      refine ⟨hfour, hb, ?_⟩
      intro i hi
      have hi' : i ∈ labels L := hLI.symm ▸ hi
      obtain ⟨p, hp, hpi⟩ := mem_image.mp hi'
      exact ⟨p, mem_filter.mpr ⟨(mem_filter.mp hp).1, hpi⟩, (mem_filter.mp hp).2⟩
  have hmid : G.card ≤ k ^ 4 * F.card := hmass.trans (Nat.mul_le_mul_right _ hcount)
  exact (Nat.not_le_of_lt hupper) (hgood.trans (by
    simpa [d, Nat.mul_assoc] using Nat.mul_le_mul_left (4 * s) hmid))

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R3
