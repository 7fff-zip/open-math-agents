import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Interval

/-!
After removing the anchors, each of the two generating secants of a point
contains at most one competing point. Thinning away those competitors leaves
a family in which each generating secant meets the retained set only once.
The finite thinning estimate is proved below.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Retain compatible four-element blocks while excluding the at most two
forbidden neighbors of every selected vertex. The factor is 2^(4 + 4*2). -/
def H1 : Prop :=
  ∀ (α β : Type) (U : Finset α) (A : Finset β) (E : β → Finset α) (F : α → Finset α),
    (∀ p ∈ U, (F p).card ≤ 2) →
    (∀ i ∈ A, E i ⊆ U ∧ (E i).card = 4 ∧ ∀ p ∈ E i, Disjoint (E i) (F p)) →
    ∃ W ⊆ U, (∀ p ∈ W, Disjoint W (F p)) ∧
      A.card ≤ 4096 * (A.filter fun i => E i ⊆ W).card

/-- Four-point lines on intersections with private generating secants. Each
of the two secants through p contains exactly one point of W. The uniform
error K handles bounded anchor sets in the little-o estimate in |B|^4. -/
def H2 : Prop :=
  ∀ s : ℕ, 0 < s → ∃ K : ℕ, ∀ B W : Finset ℝ²,
    Disjoint W B → NonCollinearFor 5 ((W ∪ B : Finset ℝ²) : Set ℝ²) →
    (∀ p ∈ W, ∃ L ∈ B.offDiag.image (fun ab => line[ℝ, ab.1, ab.2]),
      ∃ M ∈ B.offDiag.image (fun ab => line[ℝ, ab.1, ab.2]),
        L ≠ M ∧ W.filter (fun x => x ∈ L) = {p} ∧ W.filter (fun x => x ∈ M) = {p}) →
    s * (linesWithPointsFor 4 (W : Set ℝ²)).ncard ≤ B.card ^ 4 + K

/-- Average over all samples S. Keep p when S contains p and misses F p.
For a fixed block the successful samples contain an interval in the powerset. -/
lemma block_thinning : H1 := by
  classical
  intro α β U A E F small spec
  let clean (S : Finset α) := S.filter fun p => Disjoint S (F p)
  let good (i : β) (S : Finset α) := E i ⊆ clean S
  let samples := U.powerset
  have freq (i : β) (hi : i ∈ A) :
      samples.card ≤ 4096 * (samples.filter (good i)).card := by
    obtain ⟨hEU, hfour, compatible⟩ := spec i hi
    let D := (E i).biUnion F
    have hD : D.card ≤ 8 := calc
      D.card ≤ ∑ p ∈ E i, (F p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ E i, 2 := Finset.sum_le_sum fun p hp => small p (hEU hp)
      _ = 8 := by simp [hfour]
    have separates : E i ⊆ U \ D := by
      intro p hp
      refine Finset.mem_sdiff.mpr ⟨hEU hp, ?_⟩
      intro hd
      obtain ⟨q,hq,hpq⟩ := Finset.mem_biUnion.mp hd
      exact Finset.disjoint_left.mp (compatible q hq) hp hpq
    have incl : Finset.Icc (E i) (U \ D) ⊆ samples.filter (good i) := by
      intro S hS
      obtain ⟨hES,hSU⟩ := Finset.mem_Icc.mp hS
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSU.trans Finset.sdiff_subset), ?_⟩
      intro p hp
      refine Finset.mem_filter.mpr ⟨hES hp, Finset.disjoint_left.mpr ?_⟩
      intro q hq hqp
      exact (Finset.mem_sdiff.mp (hSU hq)).2 (Finset.mem_biUnion.mpr ⟨p,hp,hqp⟩)
    have hexp : U.card ≤ 12 + ((U \ D).card - (E i).card) := by
      have := Finset.card_le_card_sdiff_add_card (s := U) (t := D)
      have := Finset.card_le_card separates
      omega
    calc samples.card = 2 ^ U.card := Finset.card_powerset _
         _ ≤ 2 ^ (12 + ((U \ D).card - (E i).card)) := Nat.pow_le_pow_right (by decide) hexp
         _ = 4096 * (Finset.Icc (E i) (U \ D)).card := by
           rw [pow_add, Finset.card_Icc_finset separates]
           rfl
         _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card incl)
  have ne : samples.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨S, hS, best⟩ := Finset.exists_max_image samples
    (fun V => (A.filter fun i => good i V).card) ne
  refine ⟨clean S, (Finset.filter_subset _ _).trans (Finset.mem_powerset.mp hS), ?_, ?_⟩
  · intro p hp
    exact (Finset.mem_filter.mp hp).2.mono_left (Finset.filter_subset _ _)
  · have swap : (∑ i ∈ A, (samples.filter (good i)).card) =
        ∑ V ∈ samples, (A.filter fun i => good i V).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow good
    apply Nat.le_of_mul_le_mul_left _ (Finset.card_pos.mpr ne)
    calc samples.card * A.card = ∑ _i ∈ A, samples.card := by simp [Nat.mul_comm]
         _ ≤ ∑ i ∈ A, 4096 * (samples.filter (good i)).card := Finset.sum_le_sum freq
         _ = 4096 * ∑ V ∈ samples, (A.filter fun i => good i V).card := by
           rw [← Finset.mul_sum, swap]
         _ ≤ 4096 * ∑ _V ∈ samples, (A.filter fun i => good i S).card :=
           Nat.mul_le_mul_left _ (Finset.sum_le_sum best)
         _ = _ := by simp [good, Nat.mul_left_comm]

-- The pencil count and the deletion estimate are from the grid
-- reduction R3.H2.R4. They apply before the private secants are selected.
lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma line_mem_four_of_subset {S U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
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

lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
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

lemma anchor_meeting_lines_bound {T B : Finset ℝ²} (hBT : B ⊆ T) :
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

lemma anchor_line_cap_two {T B : Finset ℝ²} (hBT : B ⊆ T)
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

lemma anchor_free_four_lines_density {T B : Finset ℝ²} {s C : ℕ}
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

private lemma secant_thinning (thin : H1) (U : Finset ℝ²)
    (J : Finset (AffineSubspace ℝ ℝ²))
    (cap : ∀ L ∈ J, (U.filter fun x => x ∈ L).card ≤ 2)
    (joins : ∀ L ∈ J, ∃ a b : ℝ², L = line[ℝ,a,b])
    (cover : ∀ p ∈ U, ∃ L ∈ J, ∃ M ∈ J, L ≠ M ∧ p ∈ L ∧ p ∈ M) :
    ∃ W ⊆ U, (∀ p ∈ W, ∃ L ∈ J, ∃ M ∈ J, L ≠ M ∧
      W.filter (fun x => x ∈ L) = {p} ∧ W.filter (fun x => x ∈ M) = {p}) ∧
      (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤
        4096 * (linesWithPointsFor 4 (W : Set ℝ²)).ncard := by
  have pick (p : ℝ²) : ∃ L M : AffineSubspace ℝ ℝ²,
      p ∈ U → L ∈ J ∧ M ∈ J ∧ L ≠ M ∧ p ∈ L ∧ p ∈ M := by
    by_cases hp : p ∈ U
    · obtain ⟨L, hL, M, hM, spec⟩ := cover p hp
      exact ⟨L, M, fun _ => ⟨hL, hM, spec⟩⟩
    · exact ⟨⊥, ⊥, fun h => (hp h).elim⟩
  choose L M hLM using pick
  let E := fun l : AffineSubspace ℝ ℝ² => U.filter fun p => p ∈ l
  let F := fun p => ((E (L p)).erase p) ∪ ((E (M p)).erase p)
  let A := (four_lines_finite U).toFinset
  have small (p : ℝ²) (hp : p ∈ U) : (F p).card ≤ 2 := by
    obtain ⟨hl, hm, _, hpl, hpm⟩ := hLM p hp
    have left : p ∈ E (L p) := Finset.mem_filter.mpr ⟨hp, hpl⟩
    have right : p ∈ E (M p) := Finset.mem_filter.mpr ⟨hp, hpm⟩
    calc (F p).card ≤ ((E (L p)).erase p).card + ((E (M p)).erase p).card :=
            Finset.card_union_le _ _
         _ ≤ 2 := by
            rw [Finset.card_erase_of_mem left, Finset.card_erase_of_mem right]
            have := cap _ hl
            have := cap _ hm
            dsimp only [E]
            omega
  have compat (l) (hl : l ∈ A) (p) (hp : p ∈ E l) :
      Disjoint (E l) (F p) := by
    have hl4 := (Set.Finite.mem_toFinset _).mp hl
    obtain ⟨hpU, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hL, hM, _, hpL, hpM⟩ := hLM p hpU
    have avoid (m) (hm : m ∈ J) (hpm : p ∈ m) :
        Disjoint (E l) ((E m).erase p) := by
      apply Finset.disjoint_left.mpr
      intro q hq hother
      obtain ⟨hne, hqm⟩ := Finset.mem_erase.mp hother
      have same : l = m := by
        obtain ⟨a, b, he⟩ := joins m hm
        rw [← line_through hl4 hpl (Finset.mem_filter.mp hq).2 hne.symm]
        rw [he] at hpm hqm ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpm (Finset.mem_filter.mp hqm).2 hne.symm
      have h2 := cap l (same ▸ hm)
      have h4 := four_points hl4
      omega
    exact Finset.disjoint_union_right.mpr ⟨avoid _ hL hpL, avoid _ hM hpM⟩
  obtain ⟨W,hWU,clean,keep⟩ := thin _ _ U A E F small (fun l hl =>
    ⟨Finset.filter_subset _ _, four_points ((Set.Finite.mem_toFinset _).mp hl), compat l hl⟩)
  refine ⟨W,hWU,?_,?_⟩
  · intro p hp
    obtain ⟨hl,hm,hne,hpl,hpm⟩ := hLM p (hWU hp)
    have onlyPoint (m) (hpm' : p ∈ m) (hsub : (E m).erase p ⊆ F p) :
        W.filter (fun x => x ∈ m) = {p} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq, hqm⟩
        by_contra hne'
        exact Finset.disjoint_left.mp (clean p hp) hq (hsub (Finset.mem_erase.mpr
          ⟨hne', Finset.mem_filter.mpr ⟨hWU hq, hqm⟩⟩))
      · rintro rfl
        exact ⟨hp, hpm'⟩
    exact ⟨_,hl,_,hm,hne,onlyPoint _ hpl Finset.subset_union_left,
      onlyPoint _ hpm Finset.subset_union_right⟩
  · rw [Set.ncard_eq_toFinset_card _ (four_lines_finite U),
      Set.ncard_eq_toFinset_card _ (four_lines_finite W)]
    refine keep.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro l hl
    simp only [Finset.mem_filter] at hl
    exact (Set.Finite.mem_toFinset _).mpr
      (line_mem_four_of_subset hWU ((Set.Finite.mem_toFinset _).mp hl.1) hl.2)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7.H2 := by
  intro thin sparse s hs
  obtain ⟨K,bound⟩ := sparse (6*s*4096*2) (by positivity)
  refine ⟨max (4*3*s^2) (K+1), ?_⟩
  intro T B hN hnc hBT cheap gen
  by_contra! dense
  let U := T \ B
  let J := B.offDiag.image (fun ab => line[ℝ,ab.1,ab.2])
  have retained : 5 * T.card^2 ≤ 6*s*(linesWithPointsFor 4 (U : Set ℝ²)).ncard :=
    anchor_free_four_lines_density hBT cheap ((le_max_left _ _).trans hN) dense
  have joins (l) (hl : l ∈ J) : ∃ a b : ℝ², l = line[ℝ,a,b] := by
    obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨a,b,rfl⟩
  have cover (p) (hp : p ∈ U) : ∃ l ∈ J, ∃ m ∈ J, l ≠ m ∧ p ∈ l ∧ p ∈ m := by
    obtain ⟨ht, hb⟩ := Finset.mem_sdiff.mp hp
    rcases gen p ht with h | ⟨a,ha,b,hb',c,hc,d,hd,hab,hcd,rest⟩
    · exact (hb h).elim
    · exact ⟨_, Finset.mem_image.mpr ⟨(a,b), Finset.mem_offDiag.mpr ⟨ha,hb',hab⟩,rfl⟩,
        _, Finset.mem_image.mpr ⟨(c,d), Finset.mem_offDiag.mpr ⟨hc,hd,hcd⟩,rfl⟩,rest⟩
  obtain ⟨W,hWU,priv,keep⟩ := secant_thinning thin U J
    (fun _ hl => anchor_line_cap_two hBT hnc hl) joins cover
  have disj : Disjoint W B := Finset.disjoint_left.mpr fun _ hp =>
    (Finset.mem_sdiff.mp (hWU hp)).2
  have sub : W ∪ B ⊆ T := Finset.union_subset (hWU.trans Finset.sdiff_subset) hBT
  have upper := bound B W disj (NonCollinearFor.subset (Finset.coe_subset.mpr sub) hnc) priv
  have lower := retained.trans (Nat.mul_le_mul_left (6*s) keep)
  have budget : B.card^4 ≤ 9*T.card^2 := by
    calc B.card^4 = (B.card^2)^2 := by ring
         _ ≤ (3*T.card)^2 := Nat.pow_le_pow_left cheap _
         _ = 9*T.card^2 := by ring
  have hK := (le_max_right (4*3*s^2) (K+1)).trans hN
  have hsq : T.card ≤ T.card^2 := Nat.le_self_pow (by decide) _
  nlinarith

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R2
