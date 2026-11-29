import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R2

/-!
Thin a covered configuration so that the two chosen anchor lines through each retained
point contain no other retained point. Four collinear points cannot obstruct one another
in this thinning, since a covering line contains at most two white points.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R1

open EuclideanGeometry
open scoped Classical
open OMA.R_Erdos101_erdos_101_R3_H2_R4

/-- Mark the vertices by independent fair coins. Keep a marked vertex precisely when
all its forbidden neighbours are unmarked. Each prescribed four-set survives with
probability at least two to the power minus twelve, even with unbounded incoming degree. -/
def H1 : Prop :=
  ∀ (α ι : Type) [DecidableEq α] (V : Finset α) (I : Finset ι) (D : α → Finset α) (E : ι → Finset α),
    (∀ p ∈ V, (D p).card ≤ 2) →
    (∀ i ∈ I, E i ⊆ V ∧ (E i).card = 4 ∧ ∀ p ∈ E i, Disjoint (E i) (D p)) →
    ∃ U ⊆ V, (∀ p ∈ U, Disjoint U (D p)) ∧
      I.card ≤ 4096 * (I.filter (fun i => E i ⊆ U)).card

/-- Sparsity in a configuration with two private anchor secants at each white point.
The secants chosen for different white points are necessarily all distinct. -/
def H2 : Prop :=
  ∀ (C s : ℕ), 0 < s → ∃ N : ℕ, ∀ U B : Finset ℝ²,
    N ≤ U.card → Disjoint U B → NonCollinearFor 5 ((U ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card ^ 2 ≤ C * U.card →
    (∀ p ∈ U, ∃ L M : AffineSubspace ℝ ℝ², L ≠ M ∧
      ∀ A ∈ ({L, M} : Finset (AffineSubspace ℝ ℝ²)),
        (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ A = line[ℝ, a, b]) ∧
        U.filter (fun q => q ∈ A) = {p}) →
    s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard < U.card ^ 2

lemma other_point_avoids {W B : Finset ℝ²} {L A : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (W : Set ℝ²))
    (hA : (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ A = line[ℝ, a, b]) ∧
      (W.filter (fun q => q ∈ A)).card ≤ 2)
    {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L) (hpA : p ∈ A) (hne : q ≠ p) : q ∉ A := by
  intro hqA
  obtain ⟨⟨a, _, b, _, _, rfl⟩, hcap⟩ := hA
  have he := (line_through hL hq hp hne).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hqA hpA hne)
  rw [← he, four_points hL] at hcap
  omega

lemma thin_grid (select : H1) {W B : Finset ℝ²} {M0 M1 : Finset (AffineSubspace ℝ ℝ²)}
    (hd : Disjoint M0 M1)
    (hM : ∀ M ∈ M0 ∪ M1, (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ, a, b]) ∧
      (W.filter (fun q => q ∈ M)).card ≤ 2)
    (cover : ∀ p ∈ W, (∃ L ∈ M0, p ∈ L) ∧ (∃ L ∈ M1, p ∈ L)) :
    ∃ U ⊆ W, (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤
      4096 * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ∧
      ∀ p ∈ U, ∃ L M : AffineSubspace ℝ ℝ², L ≠ M ∧
        ∀ A ∈ ({L, M} : Finset (AffineSubspace ℝ ℝ²)),
          (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ A = line[ℝ, a, b]) ∧
          U.filter (fun q => q ∈ A) = {p} := by
  have pick (p : ℝ²) : ∃ L M : AffineSubspace ℝ ℝ²,
      p ∈ W → L ∈ M0 ∧ M ∈ M1 ∧ p ∈ L ∧ p ∈ M := by
    by_cases hp : p ∈ W
    · obtain ⟨⟨L, hL, hpL⟩, M, hM', hpM⟩ := cover p hp
      exact ⟨L, M, fun _ => ⟨hL, hM', hpL, hpM⟩⟩
    · exact ⟨⊥, ⊥, fun h => (hp h).elim⟩
  choose L M chosen using pick
  let others (p : ℝ²) (A : AffineSubspace ℝ ℝ²) := (W.filter (fun q => q ∈ A)).erase p
  let D (p : ℝ²) := others p (L p) ∪ others p (M p)
  let I := (four_lines_finite W).toFinset
  let E (A : AffineSubspace ℝ ℝ²) := W.filter (fun p => p ∈ A)
  have hD (p) (hp : p ∈ W) : (D p).card ≤ 2 := by
    obtain ⟨hl, hm, hpl, hpm⟩ := chosen p hp
    have single (A) (ha : A ∈ M0 ∪ M1) (hpa : p ∈ A) : (others p A).card ≤ 1 := by
      have hcap := (hM A ha).2
      dsimp only [others]
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpa⟩)]
      exact Nat.sub_le_sub_right hcap 1
    exact (Finset.card_union_le ..).trans (Nat.add_le_add
      (single _ (Finset.mem_union_left _ hl) hpl) (single _ (Finset.mem_union_right _ hm) hpm))
  have hE (A) (ha : A ∈ I) : E A ⊆ W ∧ (E A).card = 4 ∧
      ∀ p ∈ E A, Disjoint (E A) (D p) := by
    have hfour := (Set.Finite.mem_toFinset _).mp ha
    refine ⟨Finset.filter_subset .., four_points hfour, ?_⟩
    intro p hp
    obtain ⟨hpW, hpA⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl, hm, hpl, hpm⟩ := chosen p hpW
    apply Finset.disjoint_left.mpr
    intro q hq hdq
    have avoid (T) (ht : T ∈ M0 ∪ M1) (hpt : p ∈ T) : q ∉ others p T := by
      intro h
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
      exact other_point_avoids hfour (hM T ht) hpA (Finset.mem_filter.mp hq).2 hpt hne
        (Finset.mem_filter.mp hmem).2
    exact (Finset.mem_union.mp hdq).elim (avoid _ (Finset.mem_union_left _ hl) hpl)
      (avoid _ (Finset.mem_union_right _ hm) hpm)
  obtain ⟨U, hUW, hind, hcount⟩ := select _ _ W I D E hD hE
  refine ⟨U, hUW, ?_, ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ (four_lines_finite W),
      Set.ncard_eq_toFinset_card _ (four_lines_finite U)]
    refine hcount.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro A h
    obtain ⟨ha, hinc⟩ := Finset.mem_filter.mp h
    exact (Set.Finite.mem_toFinset _).mpr (line_mem_four_of_subset hUW
      ((Set.Finite.mem_toFinset _).mp ha) hinc)
  · intro p hp
    obtain ⟨hl, hm, hpl, hpm⟩ := chosen p (hUW hp)
    refine ⟨L p, M p, fun he => Finset.disjoint_left.mp hd hl (he ▸ hm), ?_⟩
    intro A ha
    have private_line (T) (ht : T ∈ M0 ∪ M1) (hpt : p ∈ T) (hsub : others p T ⊆ D p) :
        (∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ T = line[ℝ, a, b]) ∧ U.filter (fun q => q ∈ T) = {p} := by
      refine ⟨(hM T ht).1, ?_⟩
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hq, hqT⟩ => ?_, fun he => he ▸ ⟨hp, hpt⟩⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hind p hp) hq (hsub (Finset.mem_erase.mpr
        ⟨hne, Finset.mem_filter.mpr ⟨hUW hq, hqT⟩⟩))
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact private_line _ (Finset.mem_union_left _ hl) hpl Finset.subset_union_left
    · exact private_line _ (Finset.mem_union_right _ hm) hpm Finset.subset_union_right

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2.H2 := by
  intro select sparse K δ hδ _
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / δ)
  have hspos : 0 < s := Nat.cast_pos.mp ((one_div_pos.mpr hδ).trans hs)
  have hcoeff : 1 ≤ (s : ℝ) * δ := ((div_lt_iff₀ hδ).mp hs).le
  let t := 4096 * s
  have ht : 0 < t := Nat.mul_pos (by decide) hspos
  obtain ⟨N, hN⟩ := sparse (K * (2 * t)) t ht
  refine ⟨2 * t * N, ?_⟩
  intro W B hW hd hnc hb M0 M1 hdis _ hlines hcover
  by_contra! dense
  have hwden : W.card ^ 2 ≤ s * (linesWithPointsFor 4 (W : Set ℝ²)).ncard := by
    have h := mul_le_mul_of_nonneg_left dense (Nat.cast_nonneg s)
    have h' := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (W.card : ℝ))
    exact_mod_cast (show (W.card : ℝ) ^ 2 ≤
      (s : ℝ) * ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ) by nlinarith)
  obtain ⟨U, hUW, hret, hprivate⟩ := thin_grid select hdis hlines hcover
  have hden : W.card ^ 2 ≤ t * (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
    simpa [t, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
      hwden.trans (Nat.mul_le_mul_left s hret)
  have hsize : W.card ≤ 2 * t * U.card := by
    apply grid_subset_size_bound ht
    have h := Nat.mul_le_mul_left 5 hden
    nlinarith
  have hnU := Nat.le_of_mul_le_mul_left (hW.trans hsize) (show 0 < 2 * t by positivity)
  have hB : B.card ^ 2 ≤ K * (2 * t) * U.card := by
    simpa [Nat.mul_assoc] using hb.trans (Nat.mul_le_mul_left K hsize)
  have hsmall := hN U B hnU (Finset.disjoint_left.mpr fun _ hp => Finset.disjoint_left.mp hd (hUW hp))
    (NonCollinearFor.subset (Finset.coe_subset.mpr (Finset.union_subset_union_left hUW)) hnc)
    hB hprivate
  exact (not_lt_of_ge ((Nat.pow_le_pow_left (Finset.card_le_card hUW) 2).trans hden)) hsmall

end OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R2_H2_R1
