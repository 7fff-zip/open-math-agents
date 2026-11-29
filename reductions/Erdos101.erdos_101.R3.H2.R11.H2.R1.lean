import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11

/-!
On a four-point line avoiding the anchors, choose two generating secants for
each point. Lines where two points use the same endpoint cost at most
16 |B| |T| in total. The remaining incidence problem counts lines with four
disjoint sets of witnesses.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Discard lines through anchors and lines on which two chosen witnesses
share an endpoint. A fixed point has at most four chosen endpoints, each
incident to at most four points on each of at most |B| anchor secants. -/
def H1 : Prop :=
  ∀ (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²),
    NonCollinearFor 5 (T : Set ℝ²) →
    (∀ p ∈ T \ B, (W p).card ≤ 4 ∧ ∀ a ∈ W p,
      ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ,a,b]) →
    ∃ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ B, p ∉ L) ∧
        ((T.filter (fun p => p ∈ L)) : Set ℝ²).PairwiseDisjoint W) ∧
      (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤ F.card + 17 * B.card * T.card

/-- Count only lines whose four nonanchors can be generated using disjoint
sets of endpoints. The witness assignment is fixed across the family. -/
def H2 : Prop :=
  ∀ s C q : ℕ, 0 < s → ∃ N : ℕ, ∀ (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (F : Finset (AffineSubspace ℝ ℝ²)), N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T \ B, W p ⊆ B ∧ (W p).card ≤ 4 ∧
      ∃ a ∈ W p, ∃ b ∈ W p, ∃ c ∈ W p, ∃ d ∈ W p,
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) →
    (∀ a ∈ B, B.card ≤ q * ((T \ B).filter
      (fun p => ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ,a,b])).card) →
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ p ∈ B, p ∉ L) ∧
      ((T.filter (fun p => p ∈ L)) : Set ℝ²).PairwiseDisjoint W) →
    s * F.card < T.card ^ 2

private lemma union_bound {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (f : ι → Finset α) (k : ℕ) (h : ∀ i ∈ I, (f i).card ≤ k) :
    (I.biUnion f).card ≤ I.card * k := calc
  _ ≤ ∑ i ∈ I, (f i).card := card_biUnion_le
  _ ≤ ∑ _i ∈ I, k := sum_le_sum h
  _ = _ := by simp

private lemma secant_bound (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 4 := by
  by_contra! large
  obtain ⟨S, hS, hfive⟩ := exists_subset_card_eq (show 5 ≤ _ from large)
  apply cap (S : Set ℝ²) (fun p hp => (mem_filter.mp (hS hp)).1) S.finite_toSet
    (by simpa using hfive)
  have col : Collinear ℝ (line[ℝ,a,b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun p hp => ?_⟩
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
  exact col.subset fun p hp => (mem_filter.mp (hS hp)).2

theorem discard_bound : H1 := by
  intro T B W cap hw
  let U := T \ B
  let near (a : ℝ²) := B.biUnion fun b => T.filter (fun p => p ∈ line[ℝ,a,b])
  have hn (a : ℝ²) : (near a).card ≤ B.card * 4 :=
    union_bound _ _ _ fun b _ => secant_bound T cap a b
  let nbr (p : ℝ²) := (W p).biUnion near
  have hd (p : ℝ²) (hp : p ∈ U) : (nbr p).card ≤ 16 * B.card := calc
    _ ≤ (W p).card * (B.card * 4) := union_bound _ _ _ fun a _ => hn a
    _ ≤ 4 * (B.card * 4) := Nat.mul_le_mul_right _ (hw p hp).1
    _ = _ := by ring
  let collisions := U.biUnion fun p => (nbr p).image (fun r => line[ℝ,p,r])
  have hc : collisions.card ≤ U.card * (16 * B.card) :=
    union_bound _ _ _ fun p hp => card_image_le.trans (hd p hp)
  let anchors := B.biUnion fun a => T.image (fun r => line[ℝ,a,r])
  have ha : anchors.card ≤ B.card * T.card :=
    union_bound _ _ _ fun _ _ => card_image_le
  let lines := linesWithPointsFor 4 (T : Set ℝ²)
  have fin : lines.Finite := by
    apply (T.finite_toSet.image2 (fun a b => line[ℝ,a,b]) T.finite_toSet).subset
    rintro L ⟨⟨a, ha, b, hb, _, he⟩, _⟩
    exact ⟨a, ha, b, hb, he⟩
  let F := fin.toFinset \ (anchors ∪ collisions)
  refine ⟨F, ?_, ?_⟩
  · intro L hL
    obtain ⟨hl, hbad⟩ := mem_sdiff.mp hL
    have hfour := fin.mem_toFinset.mp hl
    obtain ⟨⟨x, hx, y, hy, hxy, he⟩, _⟩ := hfour
    have join {p r : ℝ²} (hp : p ∈ L) (hr : r ∈ L) (hne : p ≠ r) :
        line[ℝ,p,r] = L := by
      subst L
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hr hne
    have avoids (a : ℝ²) (hab : a ∈ B) (hal : a ∈ L) : False := by
      apply hbad
      apply mem_union_left
      apply mem_biUnion.mpr
      refine ⟨a, hab, mem_image.mpr ?_⟩
      by_cases hax : a = x
      · exact ⟨y, hy, hax ▸ he⟩
      · exact ⟨x, hx, join hal (he ▸ left_mem_affineSpan_pair ℝ x y) hax⟩
    refine ⟨fin.mem_toFinset.mp hl, avoids, ?_⟩
    intro p hp r hr hpr
    obtain ⟨hpt, hpl⟩ := mem_filter.mp hp
    obtain ⟨hrt, hrl⟩ := mem_filter.mp hr
    have hpu : p ∈ U := mem_sdiff.mpr ⟨hpt, fun h => avoids p h hpl⟩
    have hru : r ∈ U := mem_sdiff.mpr ⟨hrt, fun h => avoids r h hrl⟩
    apply Finset.disjoint_left.mpr
    intro a hap har
    obtain ⟨b, hb, _, hline⟩ := (hw r hru).2 a har
    have hrn : r ∈ nbr p := mem_biUnion.mpr
      ⟨a, hap, mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hrt, hline⟩⟩⟩
    exact hbad (mem_union_right _ (mem_biUnion.mpr
      ⟨p, hpu, mem_image.mpr ⟨r, hrn, join hpl hrl hpr⟩⟩))
  · change lines.ncard ≤ _
    rw [Set.ncard_eq_toFinset_card _ fin]
    have cover : fin.toFinset ⊆ F ∪ (anchors ∪ collisions) := by
      intro L hL
      by_cases h : L ∈ anchors ∪ collisions
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hL, h⟩)
    have bound := (card_le_card cover).trans (card_union_le ..)
    have bad := card_union_le anchors collisions
    have hu := Nat.mul_le_mul_right (16 * B.card)
      (show U.card ≤ T.card from card_le_card sdiff_subset)
    nlinarith only [bound, bad, ha, hc, hu]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11.H2 := by
  intro discard sparse s C q hs
  obtain ⟨M, hM⟩ := sparse (2*s) C q (by omega)
  refine ⟨max M ((34*s)^2*C + 1), ?_⟩
  intro T B hN cap sub budget gen deg
  let sec (A : Finset ℝ²) (p : ℝ²) := ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  have pick (p : ℝ²) (hp : p ∈ T \ B) : ∃ A : Finset ℝ², A ⊆ B ∧ A.card ≤ 4 ∧
      sec A p ∧ ∀ x ∈ A, ∃ y ∈ B, x ≠ y ∧ p ∈ line[ℝ,x,y] := by
    obtain ⟨ht, hout⟩ := mem_sdiff.mp hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h₁, h₂⟩ :=
      (gen p ht).resolve_left hout
    let A : Finset ℝ² := {a,b,c,d}
    refine ⟨A, ?_, ?_, ?_, ?_⟩
    · simp [A, insert_subset_iff, ha, hb, hc, hd]
    · have h := card_insert_le a ({b,c,d} : Finset ℝ²)
      have i := card_insert_le b ({c,d} : Finset ℝ²)
      have j := card_insert_le c ({d} : Finset ℝ²)
      simp only [card_singleton] at j
      dsimp [A]
      omega
    · exact ⟨a, by simp [A], b, by simp [A], c, by simp [A], d, by simp [A],
        hab, hcd, hne, h₁, h₂⟩
    · intro x hx
      simp only [A,mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨b,hb,hab,h₁⟩
      · exact ⟨a,ha,hab.symm,by simpa only [Set.pair_comm x a] using h₁⟩
      · exact ⟨d,hd,hcd,h₂⟩
      · exact ⟨c,hc,hcd.symm,by simpa only [Set.pair_comm x c] using h₂⟩
  choose! W hsub hcard hsec hpartner using pick
  obtain ⟨F, hF, bound⟩ := discard T B W cap fun p hp =>
    ⟨hcard p hp, hpartner p hp⟩
  have gap := hM T B W F (by omega) cap sub budget
    (fun p hp => ⟨hsub p hp, hcard p hp, hsec p hp⟩) deg hF
  have scale : 34*s*B.card ≤ T.card := by
    have sq : (34*s*B.card)^2 ≤ T.card^2 := calc
      _ = (34*s)^2 * B.card^2 := by ring
      _ ≤ (34*s)^2 * (C*T.card) := Nat.mul_le_mul_left _ budget
      _ = ((34*s)^2*C)*T.card := by ring
      _ ≤ T.card*T.card := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
    nlinarith only [sq]
  nlinarith only [gap, Nat.mul_le_mul_left (2*s) bound, Nat.mul_le_mul_right T.card scale]

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1
