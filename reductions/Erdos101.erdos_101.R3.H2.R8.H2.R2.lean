import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8
import Mathlib.Data.Finset.Interval
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
Reduce to counting transversals whose eight witness secants each contain exactly
three points. A local certificate prescribes at most twenty inclusions and eight
exclusions. Double counting gives one subset preserving at least one in every
2 ^ 28 transversals with all eight secants reduced to triples. The anchor budget
then converts the subquartic estimate into the required subquadratic estimate.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2

open EuclideanGeometry Finset
open scoped Classical

/-- On a single transversal, keep its four marked points and their sixteen anchors.
Each of the eight witness secants has at most one further point to delete. The
general-position condition makes these deletions compatible with all twenty marks. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (p : Fin 4 → ℝ²)
    (w : Fin 4 → Fin 4 → ℝ²), NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) → (∀ a ∈ B, a ∉ L) →
    Function.Injective p → (∀ i, p i ∈ T \ B ∧ p i ∈ L) →
    (∀ i, (∀ j, w i j ∈ B) ∧ w i 0 ≠ w i 1 ∧ w i 2 ≠ w i 3 ∧
      line[ℝ, w i 0, w i 1] ≠ line[ℝ, w i 2, w i 3] ∧
      p i ∈ line[ℝ, w i 0, w i 1] ∧ p i ∈ line[ℝ, w i 2, w i 3]) →
    (∀ i k, i ≠ k → ∀ a b j, w i a ≠ w i b → w k j ∉ line[ℝ, w i a, w i b]) →
    ∃ K ⊆ T, ∃ D ⊆ T, Disjoint K D ∧ K.card ≤ 20 ∧ D.card ≤ 8 ∧
      ∀ X : Finset ℝ², K ⊆ X → X ⊆ T \ D → ∀ i, p i ∈ X ∧ (∀ j, w i j ∈ X) ∧
        X.filter (fun x => x ∈ line[ℝ, w i 0, w i 1]) = {p i, w i 0, w i 1} ∧
        X.filter (fun x => x ∈ line[ℝ, w i 2, w i 3]) = {p i, w i 2, w i 3}

/-- Uniform subquartic transversal count in the number of anchors. Each marked
point has two secants which meet the entire configuration in prescribed triples.
No bound on the size of the ambient configuration is required. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ C : ℕ, ∀ (S A : Finset ℝ²), NonCollinearFor 5 (S : Set ℝ²) →
    A ⊆ S → ∀ (W : ℝ² → Fin 4 → ℝ²) (c : ℝ² → Fin 16) (F : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ F, (∀ a ∈ A, a ∉ L) ∧ ∃ p : Fin 4 → ℝ², Function.Injective p ∧
      line[ℝ, p 0, p 1] = L ∧ (∀ i, p i ∈ S \ A ∧ p i ∈ L) ∧
      (∀ i j, W (p i) j ∈ A ∧ c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩) ∧
      (∀ i k, i ≠ k → ∀ a b j, W (p i) a ≠ W (p i) b →
        W (p k) j ∉ line[ℝ, W (p i) a, W (p i) b]) ∧
      ∀ i, S.filter (fun x => x ∈ line[ℝ, W (p i) 0, W (p i) 1]) =
          {p i, W (p i) 0, W (p i) 1} ∧
        S.filter (fun x => x ∈ line[ℝ, W (p i) 2, W (p i) 3]) =
          {p i, W (p i) 2, W (p i) 3}) →
    r * F.card ≤ A.card ^ 4 + C

/-- A condition forced by prescribing at most d membership bits holds for at
least a fraction 2⁻ᵈ of all subsets. Average these bounds over the family. -/
lemma common_sample {α β : Type*} [DecidableEq α] (T : Finset α) (F : Finset β)
    (good : β → Finset α → Prop) (d : ℕ)
    (cert : ∀ l ∈ F, ∃ K ⊆ T, ∃ D ⊆ T, Disjoint K D ∧ K.card + D.card ≤ d ∧
      ∀ X, K ⊆ X → X ⊆ T \ D → good l X) :
    ∃ X ⊆ T, F.card ≤ 2 ^ d * (F.filter (fun l => good l X)).card := by
  classical
  let samples := T.powerset
  have localCount (l) (hl : l ∈ F) :
      samples.card ≤ 2 ^ d * (samples.filter (good l)).card := by
    obtain ⟨K, hK, D, hD, hdis, hsize, hgood⟩ := cert l hl
    have sub : K ⊆ T \ D := fun x hx => mem_sdiff.mpr ⟨hK hx, disjoint_left.mp hdis hx⟩
    have cover : Icc K (T \ D) ⊆ samples.filter (good l) := by
      intro X hX
      obtain ⟨lo, hi⟩ := mem_Icc.mp hX
      exact mem_filter.mpr ⟨mem_powerset.mpr (hi.trans sdiff_subset), hgood X lo hi⟩
    have ek := card_le_card sub
    have ed := card_sdiff_add_card_eq_card hD
    have ex : T.card ≤ d + ((T \ D).card - K.card) := by omega
    calc
      samples.card = 2 ^ T.card := card_powerset _
      _ ≤ 2 ^ (d + ((T \ D).card - K.card)) := Nat.pow_le_pow_right (by decide) ex
      _ = 2 ^ d * (Icc K (T \ D)).card := by rw [pow_add, card_Icc_finset sub]
      _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card cover)
  have hne : samples.Nonempty := ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  let kept (X) := (F.filter (fun l => good l X)).card
  obtain ⟨X, hX, hmax⟩ := exists_max_image samples kept hne
  have swap : (∑ l ∈ F, (samples.filter (good l)).card) = ∑ Y ∈ samples, kept Y :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
  have total : samples.card * F.card ≤ samples.card * (2 ^ d * kept X) := calc
    _ = ∑ _l ∈ F, samples.card := by simp [Nat.mul_comm]
    _ ≤ ∑ l ∈ F, 2 ^ d * (samples.filter (good l)).card := sum_le_sum localCount
    _ = 2 ^ d * ∑ Y ∈ samples, kept Y := by rw [← mul_sum, swap]
    _ ≤ 2 ^ d * ∑ _Y ∈ samples, kept X := Nat.mul_le_mul_left _ (sum_le_sum hmax)
    _ = _ := by simp [Nat.mul_left_comm]
  exact ⟨X, mem_powerset.mp hX, Nat.le_of_mul_le_mul_left total (card_pos.mpr hne)⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8.H2 := by
  classical
  intro localClean sparse s hs
  let k : ℕ := 2 ^ 28
  obtain ⟨C, hC⟩ := sparse (10 * (s * k)) (by dsimp [k]; positivity)
  refine ⟨C + 1, ?_⟩
  intro T B hN cap sub cheap W hw c F lines
  let good (L : AffineSubspace ℝ ℝ²) (X : Finset ℝ²) : Prop :=
    ∃ p : Fin 4 → ℝ², Function.Injective p ∧ line[ℝ, p 0, p 1] = L ∧
      (∀ i, p i ∈ X \ (B ∩ X) ∧ p i ∈ L) ∧
      (∀ i j, W (p i) j ∈ B ∩ X ∧ c (W (p i) j) = ⟨4 * i.1 + j.1, by omega⟩) ∧
      (∀ i k, i ≠ k → ∀ a b j, W (p i) a ≠ W (p i) b →
        W (p k) j ∉ line[ℝ, W (p i) a, W (p i) b]) ∧
      ∀ i, X.filter (fun x => x ∈ line[ℝ, W (p i) 0, W (p i) 1]) =
          {p i, W (p i) 0, W (p i) 1} ∧
        X.filter (fun x => x ∈ line[ℝ, W (p i) 2, W (p i) 3]) =
          {p i, W (p i) 2, W (p i) 3}
  obtain ⟨X, hXT, hcount⟩ := common_sample T F good 28 (by
    intro L hL
    obtain ⟨four, avoids, gp, p, inj, hp, colors⟩ := lines L hL
    have sep : ∀ i j, i ≠ j → ∀ a b k, W (p i) a ≠ W (p i) b →
        W (p j) k ∉ line[ℝ, W (p i) a, W (p i) b] := fun i j hij =>
      gp _ (hp i).1 _ (hp j).1 (inj.ne hij) (hp i).2 (hp j).2
    obtain ⟨K, hK, D, hD, dis, smallK, smallD, clean⟩ :=
      localClean T B L p (fun i => W (p i)) cap sub four avoids inj hp
        (fun i => hw _ (hp i).1) sep
    refine ⟨K, hK, D, hD, dis, by omega, ?_⟩
    intro Y lo hi
    have hy := clean Y lo hi
    exact ⟨p, inj, OMA.R_Erdos101_erdos_101_R3_H2_R8.line_through four
        (hp 0).2 (hp 1).2 (inj.ne (by decide)),
      fun i => ⟨mem_sdiff.mpr ⟨(hy i).1, fun hm => (mem_sdiff.mp (hp i).1).2
        (mem_inter.mp hm).1⟩, (hp i).2⟩,
      fun i j => ⟨mem_inter.mpr ⟨(hw _ (hp i).1).1 j, (hy i).2.1 j⟩, colors i j⟩,
      sep, fun i => (hy i).2.2⟩)
  let G := F.filter (fun L => good L X)
  have bound := hC X (B ∩ X) (NonCollinearFor.subset (coe_subset.mpr hXT) cap)
    inter_subset_right W c G (by
      intro L hL
      obtain ⟨orig, ok⟩ := mem_filter.mp hL
      exact ⟨fun a ha => (lines L orig).2.1 a (mem_inter.mp ha).1, ok⟩)
  have hA : (B ∩ X).card ^ 2 ≤ 3 * T.card :=
    (Nat.pow_le_pow_left (card_le_card (inter_subset_left : B ∩ X ⊆ B)) 2).trans cheap
  have fourth : (B ∩ X).card ^ 4 ≤ 9 * T.card ^ 2 := calc
    _ = ((B ∩ X).card ^ 2) ^ 2 := by ring
    _ ≤ (3 * T.card) ^ 2 := Nat.pow_le_pow_left hA 2
    _ = _ := by ring
  have lifted : 10 * (s * F.card) ≤ (10 * (s * k)) * G.card := calc
    _ ≤ 10 * s * (k * G.card) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hcount
    _ = _ := by ring
  have slack : C < T.card ^ 2 :=
    lt_of_lt_of_le (by omega : C < T.card) (Nat.le_self_pow (by decide) _)
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2
