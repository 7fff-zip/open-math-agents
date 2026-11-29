import OMAReductions.R_Erdos101_erdos_101_R3_H2_R9
import Mathlib.Data.Finset.Interval

/-!
Thin the anchor set to obtain configurations in which every nonanchor lies on
exactly two unordered anchor pairs. Double counting over all subsets of anchors
turns a separate prescription for each line into one sample retaining a positive
fraction of the lines. The fraction depends only on the original secant degree.

Credit: @bennybuoy. The anchor-pair membership argument is from the parent reduction.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Local prescriptions for thinning the anchors. Discard lines through an anchor
and lines on which two nonanchors have a common anchor in their incident secants.
Each anchor lies on fewer than |B| secants when B is nonempty, and each secant
contains at most two nonanchors. Counting pairs of nonanchors that share a
supporting anchor gives the cubic error.
On each remaining line keep two generating pairs at each point and exclude the
other anchors on its incident secants. These four prescriptions have disjoint
supports. Each point has at most three anchors on each of at most D secants. -/
def H1 : Prop :=
  ∀ (D : ℕ) (T B : Finset ℝ²),
    let K := (B.powersetCard 2).image (fun X : Finset ℝ² => affineSpan ℝ (X : Set ℝ²))
    let sample := fun A : Finset ℝ² => A ∪ ((T \ B).filter fun p =>
      ((A.powersetCard 2).filter fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)).card = 2)
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    (∀ p ∈ T \ B, 2 ≤ (K.filter (fun L => p ∈ L)).card ∧
      (K.filter (fun L => p ∈ L)).card ≤ D) →
    ∃ F : Finset (AffineSubspace ℝ ℝ²),
      (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        F.card + B.card * T.card + 4 * B.card ^ 3 ∧
      ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        ∃ P Q : Finset ℝ², P ⊆ Q ∧ Q ⊆ B ∧
          P.card + (B.card - Q.card) ≤ 12 * D ∧
          ∀ A ∈ Finset.Icc P Q, L ∈ linesWithPointsFor 4 (sample A : Set ℝ²)

/-- Sparsity in the exact two-pair case. At each nonanchor the two generating
pairs determine different lines, since three collinear anchors give three pairs. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ S A : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) → A ⊆ S →
    A.card ^ 2 ≤ C * S.card →
    (∀ p ∈ S \ A,
      ((A.powersetCard 2).filter fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)).card = 2) →
    s * (linesWithPointsFor 4 (S : Set ℝ²)).ncard < S.card ^ 2

lemma secant_mem {B : Finset ℝ²} {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B)
    (hab : a ≠ b) : line[ℝ,a,b] ∈
      (B.powersetCard 2).image (fun X : Finset ℝ² => affineSpan ℝ (X : Set ℝ²)) := by
  apply Finset.mem_image.mpr
  refine ⟨{a,b}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hab⟩, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  · rw [Finset.coe_insert, Finset.coe_singleton]

lemma four_lines_subset (S : Finset ℝ²) :
    linesWithPointsFor 4 (S : Set ℝ²) ⊆
      (Finset.image₂ (fun p q => line[ℝ,p,q]) S S : Finset _) := by
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact Finset.mem_image₂.mpr ⟨p, hp, q, hq, he⟩

/-- Count incidences between lines and subsets of anchors. A prescription fixing
at most m decisions is satisfied by at least a fraction 1 / 2^m of all subsets. -/
lemma average_intervals {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : Finset α) (B : Finset β) (m : ℕ) (r : α → Finset β → Prop)
    (h : ∀ x ∈ F, ∃ P Q : Finset β, P ⊆ Q ∧ Q ⊆ B ∧
      P.card + (B.card - Q.card) ≤ m ∧ ∀ A ∈ Finset.Icc P Q, r x A) :
    ∃ A ⊆ B, F.card ≤ 2 ^ m * (F.filter (fun x => r x A)).card := by
  classical
  let score (A : Finset β) := (F.filter (fun x => r x A)).card
  obtain ⟨A, ha, hmax⟩ := Finset.exists_max_image B.powerset score
    ⟨B, Finset.mem_powerset.mpr (by rfl)⟩
  refine ⟨A, Finset.mem_powerset.mp ha, ?_⟩
  have row (x) (hx : x ∈ F) :
      B.powerset.card ≤ 2 ^ m * (B.powerset.filter (r x)).card := by
    obtain ⟨P, Q, hpq, hqb, hfix, hhit⟩ := h x hx
    have hsub : Finset.Icc P Q ⊆ B.powerset.filter (r x) := by
      intro A hA
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.mem_Icc.mp hA).2.trans hqb), hhit A hA⟩
    have hp := Finset.card_le_card hpq
    have hq := Finset.card_le_card hqb
    calc
      B.powerset.card = 2 ^ B.card := Finset.card_powerset _
      _ ≤ 2 ^ (m + (Q.card - P.card)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 ^ m * (Finset.Icc P Q).card := by rw [pow_add, Finset.card_Icc_finset hpq]
      _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card hsub)
  have count :
      (∑ x ∈ F, (B.powerset.filter (r x)).card) = ∑ J ∈ B.powerset, score J :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r
  have total : B.powerset.card * F.card ≤ B.powerset.card * (2 ^ m * score A) := calc
    _ = ∑ _x ∈ F, B.powerset.card := by simp [mul_comm]
    _ ≤ ∑ x ∈ F, 2 ^ m * (B.powerset.filter (r x)).card := Finset.sum_le_sum row
    _ = 2 ^ m * ∑ J ∈ B.powerset, score J := by rw [← Finset.mul_sum, count]
    _ ≤ 2 ^ m * ∑ _J ∈ B.powerset, score A :=
      Nat.mul_le_mul_left _ (Finset.sum_le_sum hmax)
    _ = _ := by simp [Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_left total (by rw [Finset.card_powerset]; positivity)

lemma loss_bound {s C b n : ℕ} (budget : b ^ 2 ≤ C * n)
    (large : (2 * s * (1 + 4 * C)) ^ 2 * C ≤ n) :
    2 * s * (b * n + 4 * b ^ 3) ≤ n ^ 2 := by
  let j := 2 * s * (1 + 4 * C)
  have sqb : (j * b) ^ 2 ≤ n ^ 2 := calc
    _ = j ^ 2 * b ^ 2 := mul_pow ..
    _ ≤ j ^ 2 * (C * n) := Nat.mul_le_mul_left _ budget
    _ = (j ^ 2 * C) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right _ large
    _ = _ := by ring
  have small : j * b ≤ n := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp sqb
  have cubic := Nat.mul_le_mul_left b budget
  calc
    _ ≤ 2 * s * (b * n + 4 * (b * (C * n))) := by
      apply Nat.mul_le_mul_left
      nlinarith only [cubic]
    _ = j * b * n := by dsimp [j]; ring
    _ ≤ n * n := Nat.mul_le_mul_right _ small
    _ = _ := by ring

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R9.H2 := by
  intro localize sparse s C D hs
  let k := 2 * s * 2 ^ (12 * D)
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨N, bound⟩ := sparse k (C * k) hk
  refine ⟨max (k * N) ((2 * s * (1 + 4 * C)) ^ 2 * C), ?_⟩
  intro T B K hN cap sub budget gen deg
  by_contra! dense
  have degrees (p) (hp : p ∈ T \ B) : 2 ≤ (K.filter (fun L => p ∈ L)).card ∧
      (K.filter (fun L => p ∈ L)).card ≤ D := by
    refine ⟨?_, deg p hp⟩
    obtain ⟨ht, hb⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨a, ha, b, hb', c, hc, d, hd, hab, hcd, hne, h₁, h₂⟩ :=
      (gen p ht).resolve_left hb
    conv_lhs => rw [← Finset.card_pair hne]
    apply Finset.card_le_card
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_filter.mpr ⟨secant_mem ha hb' hab, h₁⟩,
       Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨secant_mem hc hd hcd, h₂⟩)⟩
  let S (A : Finset ℝ²) := A ∪ ((T \ B).filter fun p =>
    ((A.powersetCard 2).filter fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)).card = 2)
  obtain ⟨F, hF, pins⟩ := localize D T B cap sub degrees
  obtain ⟨A, hAB, keep⟩ := average_intervals F B (12 * D)
    (fun L A => L ∈ linesWithPointsFor 4 (S A : Set ℝ²)) (fun L hL => (pins L hL).2)
  let V := S A
  let R := linesWithPointsFor 4 (V : Set ℝ²)
  have cover := four_lines_subset V
  have fin : R.Finite := (Finset.finite_toSet _).subset cover
  have kept : F.card ≤ 2 ^ (12 * D) * R.ncard := by
    apply keep.trans
    apply Nat.mul_le_mul_left
    rw [Set.ncard_eq_toFinset_card _ fin]
    exact Finset.card_le_card fun L hL => fin.mem_toFinset.mpr (Finset.mem_filter.mp hL).2
  have loss := loss_bound budget ((le_max_right _ _).trans hN)
  have rich : T.card ^ 2 ≤ k * R.ncard := by
    have htotal := Nat.mul_le_mul_left (2 * s) hF
    have hkeep := Nat.mul_le_mul_left (2 * s) kept
    dsimp only [k]
    nlinarith only [dense, loss, htotal, hkeep]
  have pairBound : R.ncard ≤ V.card ^ 2 := calc
    _ ≤ _ := Set.ncard_le_ncard cover (Finset.finite_toSet _)
    _ = _ := Set.ncard_coe_finset _
    _ ≤ V.card * V.card := Finset.card_image₂_le _ _ _
    _ = _ := by ring
  have size : T.card ≤ k * V.card := by
    have sq : T.card ^ 2 ≤ (k * V.card) ^ 2 := calc
      _ ≤ k * V.card ^ 2 := rich.trans (Nat.mul_le_mul_left _ pairBound)
      _ ≤ k * (k * V.card ^ 2) := Nat.le_mul_of_pos_left _ hk
      _ = _ := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp sq
  have vs : V ⊆ T := Finset.union_subset (hAB.trans sub)
    ((Finset.filter_subset ..).trans Finset.sdiff_subset)
  have big : N ≤ V.card := Nat.le_of_mul_le_mul_left
    (((le_max_left _ _).trans hN).trans size) hk
  have cheap : A.card ^ 2 ≤ (C * k) * V.card := calc
    _ ≤ B.card ^ 2 := Nat.pow_le_pow_left (Finset.card_le_card hAB) _
    _ ≤ C * T.card := budget
    _ ≤ C * (k * V.card) := Nat.mul_le_mul_left _ size
    _ = _ := by ring
  have exactPairs (p) (hp : p ∈ V \ A) :
      ((A.powersetCard 2).filter fun X : Finset ℝ² => p ∈ affineSpan ℝ (X : Set ℝ²)).card = 2 := by
    obtain ⟨hv, ha⟩ := Finset.mem_sdiff.mp hp
    exact (Finset.mem_filter.mp ((Finset.mem_union.mp hv).resolve_left ha)).2
  have small := bound V A big (fun X hX => cap X (fun _ hx => vs (hX hx)))
    Finset.subset_union_left cheap exactPairs
  exact (not_lt_of_ge (rich.trans' (Nat.pow_le_pow_left (Finset.card_le_card vs) 2))) small

end OMA.R_Erdos101_erdos_101_R3_H2_R9_H2_R2
