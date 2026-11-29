import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7

/-! Retain four-point lines by packing their points with disjoint witness secants. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R3

open EuclideanGeometry
open scoped Classical

/-- Pack pairs of witness lines without reuse, retaining a constant fraction of the
four-point lines. In the conflict graph on points, sharing a witness creates an edge.
The graph has degree at most two, and each four-point line is independent. Selecting
vertices by independent fair bits and keeping selected vertices with no selected
neighbor retains each four-point line with probability at least 2⁻¹². -/
def H1 : Prop :=
  ∀ U : Finset ℝ², ∀ w : ℝ² → Finset (AffineSubspace ℝ ℝ²),
    (∀ p ∈ U, (w p).card = 2) →
    (∀ p ∈ U, ∀ M ∈ w p, p ∈ M) →
    (∀ M, (U.filter (fun p => M ∈ w p)).card ≤ 2) →
    (∀ L ∈ linesWithPointsFor 4 (U : Set ℝ²), ∀ p ∈ U, ∀ q ∈ U,
      p ∈ L → q ∈ L → p ≠ q → Disjoint (w p) (w q)) →
    ∃ W : Finset ℝ², W ⊆ U ∧
      (∀ p ∈ W, ∀ q ∈ W, p ≠ q → Disjoint (w p) (w q)) ∧
      (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
        4096 * (linesWithPointsFor 4 (W : Set ℝ²)).ncard

/-- Count four-point lines formed by intersections of globally disjoint pairs of
anchor secants. The count is measured on the fourth-power scale of the anchor count.
The additive constant allows bounded anchor sets. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ D : ℕ, ∀ B W : Finset ℝ²,
    Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    ∀ w : ℝ² → Finset (AffineSubspace ℝ ℝ²),
    (∀ p ∈ W, (w p).card = 2 ∧ ∀ M ∈ w p,
      p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ,a,b]) →
    (∀ p ∈ W, ∀ q ∈ W, p ≠ q → Disjoint (w p) (w q)) →
    s * (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤ B.card ^ 4 + D

section

-- The incidence bounds below are adapted from the merged bipartite grid reduction R3.H2.R4.
private lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

private lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma line_mem_four_of_subset {S U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hUS : U ⊆ S) (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ U) :
    L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
  have hfilt_eq : U.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hpU, hpL⟩ => ⟨hUS hpU, hpL⟩, fun h => ⟨hsub (Finset.mem_filter.mpr h), h.2⟩⟩
  have hcard4 : (U.filter (fun p => p ∈ L)).card = 4 := by
    rw [hfilt_eq]
    exact four_points hL
  have htwo : 1 < (U.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp htwo
  have hpU := Finset.mem_filter.mp hp
  have hqU := Finset.mem_filter.mp hq
  refine ⟨⟨p, hpU.1, q, hqU.1, hpq, line_through hL hpU.2 hqU.2 hpq⟩, ?_⟩
  have he : (L : Set ℝ²) ∩ (U : Set ℝ²) = ((U.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [he, Set.ncard_coe_finset]
  exact hcard4

private lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard : ∀ L ∈ pencil, (others L).card = 3 := by
    intro L hL
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqS).1⟩
  have hsum : 3 * pencil.card = (pencil.biUnion others).card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
      mul_comm]
  rw [hsum]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hp)

private lemma anchor_meeting_lines_bound {T B : Finset ℝ²} (hBT : B ⊆ T) :
    let A := (four_lines_finite T).toFinset
    3 * (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card := by
  intro A
  have hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := fun L hL =>
    (Set.Finite.mem_toFinset _).mp hL
  have hcover : A.filter (fun L => ∃ b ∈ B, b ∈ L) ⊆ B.biUnion (fun b => A.filter (fun L => b ∈ L)) := by
    intro L hL
    obtain ⟨hLA, b, hbB, hbL⟩ := Finset.mem_filter.mp hL
    exact Finset.mem_biUnion.mpr ⟨b, hbB, Finset.mem_filter.mpr ⟨hLA, hbL⟩⟩
  have hle : (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤
      ∑ b ∈ B, (A.filter (fun L => b ∈ L)).card :=
    (Finset.card_le_card hcover).trans Finset.card_biUnion_le
  calc 3 * (A.filter (fun L => ∃ b ∈ B, b ∈ L)).card
      ≤ 3 * ∑ b ∈ B, (A.filter (fun L => b ∈ L)).card := Nat.mul_le_mul_left 3 hle
    _ = ∑ b ∈ B, 3 * (A.filter (fun L => b ∈ L)).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _b ∈ B, T.card := Finset.sum_le_sum fun b hb =>
        (pencil_bound hA (hBT hb)).trans (Nat.sub_le _ _)
    _ = B.card * T.card := by simp

private lemma anchor_line_cap_two {T B : Finset ℝ²} (hBT : B ⊆ T)
    (hnc : NonCollinearFor 5 (T : Set ℝ²)) {M : AffineSubspace ℝ ℝ²}
    (hM : M ∈ B.offDiag.image (fun ab => line[ℝ, ab.1, ab.2])) :
    ((T \ B).filter (fun p => p ∈ M)).card ≤ 2 := by
  obtain ⟨⟨a, b⟩, hab_od, hMeq⟩ := Finset.mem_image.mp hM
  dsimp only at hMeq
  subst hMeq
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hab_od
  by_contra hgt
  push Not at hgt
  let S5 : Finset ℝ² := insert a (insert b ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])))
  have ha_not : a ∉ (T \ B).filter (fun p => p ∈ line[ℝ, a, b]) := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 ha
  have hb_not : b ∉ (T \ B).filter (fun p => p ∈ line[ℝ, a, b]) := fun h =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hb
  have ha_not2 : a ∉ insert b ((T \ B).filter (fun p => p ∈ line[ℝ, a, b])) := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hab, ha_not⟩
  have hcard : 5 ≤ S5.card := by
    rw [Finset.card_insert_of_notMem ha_not2, Finset.card_insert_of_notMem hb_not]
    omega
  obtain ⟨W, hWS5, hW5⟩ := Finset.exists_subset_card_eq hcard
  have hWsub : (W : Set ℝ²) ⊆ (T : Set ℝ²) := by
    intro x hx
    have hxS5 := hWS5 hx
    simp only [S5, Finset.mem_insert, Finset.mem_filter, Finset.mem_sdiff] at hxS5
    rcases hxS5 with hxa | hxb | ⟨⟨hxT, _⟩, _⟩
    · rw [hxa]; exact hBT ha
    · rw [hxb]; exact hBT hb
    · exact hxT
  have hW_sub_L : (W : Set ℝ²) ⊆ (line[ℝ, a, b] : Set ℝ²) := by
    intro x hx
    have hxS5 := hWS5 hx
    simp only [S5, Finset.mem_insert, Finset.mem_filter] at hxS5
    rcases hxS5 with hxa | hxb | ⟨_, hxL⟩
    · rw [hxa]; exact left_mem_affineSpan_pair ℝ a b
    · rw [hxb]; exact right_mem_affineSpan_pair ℝ a b
    · exact hxL
  have hLcol : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun x hx => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
    refine ⟨r, ?_⟩
    rw [← hr, AffineMap.lineMap_apply]
  have hWcol : Collinear ℝ (W : Set ℝ²) := hLcol.subset hW_sub_L
  exact hnc (W : Set ℝ²) hWsub W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5) hWcol

private lemma anchor_free_four_lines_density {T B : Finset ℝ²} {s C : ℕ}
    (hBT : B ⊆ T) (hBsq : B.card ^ 2 ≤ C * T.card) (hT_big : 4 * C * s ^ 2 ≤ T.card)
    (hdense : T.card ^ 2 ≤ s * (linesWithPointsFor 4 (T : Set ℝ²)).ncard) :
    5 * T.card ^ 2 ≤ 6 * s * (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard := by
  let U : Finset ℝ² := T \ B
  let AT := (four_lines_finite T).toFinset
  have hAT_card : AT.card = (linesWithPointsFor 4 (T : Set ℝ²)).ncard :=
    (Set.ncard_eq_toFinset_card _ (four_lines_finite T)).symm
  have hmeet := anchor_meeting_lines_bound hBT
  have h2sBT : 2 * s * (B.card * T.card) ≤ T.card ^ 2 := by
    have hsq : (2 * s * (B.card * T.card)) ^ 2 ≤ (T.card ^ 2) ^ 2 := by
      calc (2 * s * (B.card * T.card)) ^ 2
          = 4 * s ^ 2 * B.card ^ 2 * T.card ^ 2 := by ring
        _ ≤ 4 * s ^ 2 * (C * T.card) * T.card ^ 2 := by
            have := Nat.mul_le_mul_left (4 * s ^ 2) hBsq
            exact Nat.mul_le_mul_right (T.card ^ 2) this
        _ = (4 * C * s ^ 2) * T.card ^ 3 := by ring
        _ ≤ T.card * T.card ^ 3 := Nat.mul_le_mul_right (T.card ^ 3) hT_big
        _ = (T.card ^ 2) ^ 2 := by ring
    nlinarith
  have hdisj_sub : AT.filter (fun L => ¬ ∃ b ∈ B, b ∈ L) ⊆ (four_lines_finite U).toFinset := by
    intro L hL
    obtain ⟨hLAT, hnoB⟩ := Finset.mem_filter.mp hL
    rw [Set.Finite.mem_toFinset]
    refine line_mem_four_of_subset Finset.sdiff_subset ((Set.Finite.mem_toFinset _).mp hLAT) ?_
    intro q hq
    obtain ⟨hqT, hqL⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_sdiff.mpr ⟨hqT, fun hqB => hnoB ⟨q, hqB, hqL⟩⟩
  have hpartT :
      (AT.filter (fun L => ∃ b ∈ B, b ∈ L)).card +
      (AT.filter (fun L => ¬ ∃ b ∈ B, b ∈ L)).card = AT.card :=
    Finset.card_filter_add_card_filter_not (fun L => ∃ b ∈ B, b ∈ L)
  have hU_card : (AT.filter (fun L => ¬ ∃ b ∈ B, b ∈ L)).card ≤
      (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite (T \ B))]
    exact Finset.card_le_card hdisj_sub
  have hAT_ge : T.card ^ 2 ≤ s * AT.card := by rwa [hAT_card]
  have h6meet : 6 * s * (AT.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ T.card ^ 2 := by
    have h1 : 6 * s * (AT.filter (fun L => ∃ b ∈ B, b ∈ L)).card =
        2 * s * (3 * (AT.filter (fun L => ∃ b ∈ B, b ∈ L)).card) := by ring
    rw [h1]
    exact (Nat.mul_le_mul_left (2 * s) hmeet).trans h2sBT
  have h6U : 6 * s * (AT.filter (fun L => ¬ ∃ b ∈ B, b ∈ L)).card ≤
      6 * s * (linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard :=
    Nat.mul_le_mul_left (6 * s) hU_card
  nlinarith

private lemma witnesses {T B : Finset ℝ²}
    (generated : ∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
      p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) :
    ∃ w : ℝ² → Finset (AffineSubspace ℝ ℝ²),
      ∀ p ∈ T \ B, (w p).card = 2 ∧ ∀ M ∈ w p,
        p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ,a,b] := by
  have choices : ∀ p ∈ T \ B, ∃ A : Finset (AffineSubspace ℝ ℝ²),
      A.card = 2 ∧ ∀ M ∈ A,
        p ∈ M ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ M = line[ℝ,a,b] := by
    intro p hp
    obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, distinct, hfirst, hsecond⟩ :=
      (generated p hpT).resolve_left hpB
    refine ⟨{line[ℝ,a,b], line[ℝ,c,d]}, Finset.card_pair distinct, ?_⟩
    intro M hM
    simp only [Finset.mem_insert, Finset.mem_singleton] at hM
    rcases hM with rfl | rfl
    · exact ⟨hfirst, a, ha, b, hb, hab, rfl⟩
    · exact ⟨hsecond, c, hc, d, hd, hcd, rfl⟩
  choose w hw using choices
  refine ⟨fun p => if hp : p ∈ T \ B then w p hp else ∅, fun p hp => ?_⟩
  simpa only [dif_pos hp] using hw p hp

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7.H2 := by
  intro pack sparse s hs
  let k := 6 * s * 4096
  obtain ⟨D, bound⟩ := sparse (2 * k) (by dsimp [k]; positivity)
  refine ⟨max (12 * s ^ 2) (D + 1), ?_⟩
  intro T B large cap sub budget generated
  by_contra! dense
  let U := T \ B
  let LB := B.offDiag.image (fun ab => line[ℝ, ab.1, ab.2])
  obtain ⟨w, hw⟩ := witnesses generated
  have w_mem : ∀ p ∈ U, ∀ M ∈ w p, M ∈ LB := by
    intro p hp M hM
    obtain ⟨_, a, ha, b, hb, hab, rfl⟩ := (hw p hp).2 M hM
    exact Finset.mem_image_of_mem _ (show (a, b) ∈ B.offDiag from
      Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩)
  have loads : ∀ M, (U.filter (fun p => M ∈ w p)).card ≤ 2 := by
    intro M
    by_cases hM : M ∈ LB
    · refine (Finset.card_le_card ?_).trans (anchor_line_cap_two sub cap hM)
      intro p hp
      obtain ⟨hpU, hMp⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hpU, ((hw p hpU).2 M hMp).1⟩
    · have empty : U.filter (fun p => M ∈ w p) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
          hM (w_mem p (Finset.mem_filter.mp hp).1 M (Finset.mem_filter.mp hp).2)
      simp [empty]
  have independent : ∀ L ∈ linesWithPointsFor 4 (U : Set ℝ²), ∀ p ∈ U, ∀ q ∈ U,
      p ∈ L → q ∈ L → p ≠ q → Disjoint (w p) (w q) := by
    intro L hL p hp q hq hpL hqL hpq
    refine Finset.disjoint_left.mpr fun M hMp hMq => ?_
    have hM := w_mem p hp M hMp
    obtain ⟨pM, a, _, b, _, _, rfl⟩ := (hw p hp).2 M hMp
    have qM := ((hw q hq).2 line[ℝ,a,b] hMq).1
    have eq := (line_through hL hpL hqL hpq).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne pM qM hpq)
    have capM := anchor_line_cap_two sub cap hM
    rw [← eq, four_points hL] at capM
    omega
  obtain ⟨W, hWU, hdisj, retain⟩ := pack U w (fun p hp => (hw p hp).1)
    (fun p hp M hM => ((hw p hp).2 M hM).1) loads independent
  have disjointWB : Disjoint W B := Finset.disjoint_left.mpr fun p hp hb =>
    (Finset.mem_sdiff.mp (hWU hp)).2 hb
  have subsetT : W ∪ B ⊆ T := Finset.union_subset (hWU.trans Finset.sdiff_subset) sub
  have upper := bound B W disjointWB (cap.subset (Finset.coe_subset.mpr subsetT)) w
    (fun p hp => hw p (hWU hp)) hdisj
  have residual := anchor_free_four_lines_density sub budget
    ((le_max_left _ _).trans large : 12 * s ^ 2 ≤ T.card) dense
  have kept : 5 * T.card ^ 2 ≤ k * (linesWithPointsFor 4 (W : Set ℝ²)).ncard := by
    exact residual.trans (by
      simpa only [k, Nat.mul_assoc] using Nat.mul_le_mul_left (6 * s) retain)
  have fourth : B.card ^ 4 ≤ 9 * T.card ^ 2 := by
    simpa only [← pow_mul, mul_pow, show 2 * 2 = 4 by decide, show 3 ^ 2 = 9 by decide]
      using Nat.pow_le_pow_left budget 2
  have largeD : D + 1 ≤ T.card := (le_max_right _ _).trans large
  have dlt : D < T.card ^ 2 := by
    exact (by omega : D < T.card).trans_le (Nat.le_self_pow (by decide) _)
  -- The factor in the sparsity hypothesis absorbs the squared anchor budget.
  nlinarith

end

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R3
