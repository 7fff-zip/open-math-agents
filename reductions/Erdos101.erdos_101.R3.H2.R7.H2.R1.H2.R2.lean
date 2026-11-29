import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1

/-! Thinning four-point lines to intersections of a matching of anchor secants. -/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R2

open EuclideanGeometry
open scoped Classical

/-- Select points with disjoint labels. Assign each label independently to one
of its at most two users. A block with four points and at most eight distinct
labels survives with probability at least one in 256. -/
def H1 : Prop :=
  ∀ {α β γ : Type} (U : Finset α) (A : Finset γ)
    (P : γ → Finset α) (W : α → Finset β),
    (∀ p ∈ U, (W p).card ≤ 2) →
    (∀ e, (U.filter (fun p => e ∈ W p)).card ≤ 2) →
    (∀ L ∈ A, P L ⊆ U ∧ (P L).card = 4 ∧
      ∀ p ∈ P L, ∀ q ∈ P L, p ≠ q → Disjoint (W p) (W q)) →
    ∃ V ⊆ U, (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) ∧
      A.card ≤ 256 * (A.filter (fun L => P L ⊆ V)).card

/-- Pair distinct anchor secants into a matching and retain their intersection
points. The number of four-rich lines on these intersections is little-o of
the fourth power of the number of anchors, in additive-constant form. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ B V : Finset ℝ²,
    NonCollinearFor 5 ((B ∪ V : Finset ℝ²) : Set ℝ²) → Disjoint B V →
    ∀ W : ℝ² → Finset (AffineSubspace ℝ ℝ²),
    (∀ p ∈ V, (W p).card = 2 ∧ ∀ e ∈ W p, p ∈ e ∧
      ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ e = line[ℝ, a, b]) →
    (∀ p ∈ V, ∀ q ∈ V, p ≠ q → Disjoint (W p) (W q)) →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      k * F.card ≤ B.card ^ 4 + C

set_option maxHeartbeats 100000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1.H2 := by
  intro select sparse s hs
  obtain ⟨C, bound⟩ := sparse (10 * ((4*s)*256))
  refine ⟨C+1, ?_⟩
  intro T B hN cap sub cheap gen _ U hU A lines _
  let P := fun L : AffineSubspace ℝ ℝ² => U.filter (fun p => p ∈ L)
  have four (L) (hL : L ∈ A) : (P L).card = 4 := by
    have he : (P L : Set ℝ²) = (L : Set ℝ²) ∩ U := by ext p; simp [P, and_comm]
    rw [← Set.ncard_coe_finset, he]
    exact (lines L hL).2
  have witnesses (p : ℝ²) (hp : p ∈ U) :
      ∃ S : Finset (AffineSubspace ℝ ℝ²), S.card = 2 ∧
        ∀ e ∈ S, p ∈ e ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ e = line[ℝ, a, b] := by
    obtain ⟨hT, hB⟩ := Finset.mem_sdiff.mp (hU hp)
    rcases gen p hT with h | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1, h2⟩
    · exact (hB h).elim
    refine ⟨{line[ℝ,a,b], line[ℝ,c,d]}, Finset.card_pair hne, ?_⟩
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he
    · exact ⟨h1, a, ha, b, hb, hab, rfl⟩
    · cases Finset.mem_singleton.mp he
      exact ⟨h2, c, hc, d, hd, hcd, rfl⟩
  let W := fun p => if h : p ∈ U then (witnesses p h).choose else ∅
  have spec (p) (hp : p ∈ U) : (W p).card = 2 ∧
      ∀ e ∈ W p, p ∈ e ∧ ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ e = line[ℝ, a, b] := by
    simpa [W, hp] using (witnesses p hp).choose_spec
  have capacity {a b : ℝ²} (ha : a ∈ B) (hb : b ∈ B) (hne : a ≠ b) :
      (P (line[ℝ,a,b])).card ≤ 2 :=
    (Finset.card_le_card (Finset.filter_subset_filter _ hU)).trans
      (R_Erdos101_erdos_101_R3_H2_R7_H2_R1.anchor_line_U_le_two cap sub ha hb hne)
  have load (e : AffineSubspace ℝ ℝ²) : (U.filter (fun p => e ∈ W p)).card ≤ 2 := by
    by_cases hex : ∃ p ∈ U, e ∈ W p
    · obtain ⟨p, hp, he⟩ := hex
      obtain ⟨_, a, ha, b, hb, hne, rfl⟩ := (spec p hp).2 e he
      apply le_trans (Finset.card_le_card (t := P (line[ℝ,a,b])) _) (capacity ha hb hne)
      intro x hx
      obtain ⟨hu, hw⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hu, ((spec x hu).2 _ hw).1⟩
    · have hempty : U.filter (fun p => e ∈ W p) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
          hex ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
      simp [hempty]
  obtain ⟨V, hV, independent, many⟩ := select U A P W (fun p hp => (spec p hp).1.le) load (by
    intro L hL
    refine ⟨Finset.filter_subset _ _, four L hL, ?_⟩
    intro p hp q hq hpq
    obtain ⟨hpu, hpl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqu, hql⟩ := Finset.mem_filter.mp hq
    apply Finset.disjoint_left.mpr
    intro e he he'
    obtain ⟨hpe, a, ha, b, hb, hab, rfl⟩ := (spec p hpu).2 e he
    have hqe := ((spec q hqu).2 _ he').1
    obtain ⟨⟨c, _, d, _, _, rfl⟩, _⟩ := lines L hL
    have eqL := (affineSpan_pair_eq_of_mem_of_mem_of_ne hpl hql hpq).symm.trans
      (affineSpan_pair_eq_of_mem_of_mem_of_ne hpe hqe hpq)
    have big := four _ hL
    rw [eqL] at big
    have small := capacity ha hb hab
    exact (by decide : ¬ 4 ≤ 2) (big ▸ small))
  have vun : V ⊆ T := fun _ h => (Finset.mem_sdiff.mp (hU (hV h))).1
  have cap' : NonCollinearFor 5 ((B ∪ V : Finset ℝ²) : Set ℝ²) :=
    fun X hx => cap X (hx.trans (show ((B ∪ V : Finset ℝ²) : Set ℝ²) ⊆ T from
      Finset.union_subset sub vun))
  have dis : Disjoint B V := Finset.disjoint_left.mpr fun _ hb hv =>
    (Finset.mem_sdiff.mp (hU (hV hv))).2 hb
  let F := A.filter (fun L => P L ⊆ V)
  have hf (L) (hl : L ∈ F) : L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    obtain ⟨ha, keep⟩ := Finset.mem_filter.mp hl
    obtain ⟨⟨a, hau, b, hbu, hab, rfl⟩, hc⟩ := lines L ha
    have eqS : (line[ℝ,a,b] : Set ℝ²) ∩ V = (line[ℝ,a,b] : Set ℝ²) ∩ U := by
      ext x
      exact ⟨fun h => ⟨h.1, hV h.2⟩, fun h => ⟨h.1, keep (Finset.mem_filter.mpr ⟨h.2,h.1⟩)⟩⟩
    exact ⟨⟨a, keep (Finset.mem_filter.mpr ⟨hau, left_mem_affineSpan_pair ℝ a b⟩),
      b, keep (Finset.mem_filter.mpr ⟨hbu, right_mem_affineSpan_pair ℝ a b⟩), hab, rfl⟩,
      eqS ▸ hc⟩
  have ub := bound B V cap' dis W (fun p hp => spec p (hV hp)) independent F hf
  have keepCount : A.card ≤ 256 * F.card := by
    apply le_trans many
    apply Nat.mul_le_mul_left
    apply le_of_eq
    apply congrArg Finset.card
    exact Finset.filter_congr_decidable A (fun L => P L ⊆ V) _
  have budget : B.card ^ 4 ≤ 9 * T.card ^ 2 := by
    have h := Nat.pow_le_pow_left cheap 2
    convert h using 1 <;> ring
  have absorb : C < T.card^2 := lt_of_lt_of_le (Nat.lt_of_succ_le hN)
    (Nat.le_self_pow (by decide) _)
  have scaled : 10 * ((4*s) * A.card) ≤ B.card^4 + C := calc
    _ ≤ 10 * ((4*s) * (256 * F.card)) :=
      Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left _ keepCount)
    _ = (10 * ((4*s)*256)) * F.card := by ac_rfl
    _ ≤ _ := ub
  clear * - scaled budget absorb
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R2
