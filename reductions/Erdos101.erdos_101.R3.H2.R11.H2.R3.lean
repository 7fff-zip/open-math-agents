import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11

-- Credit: @bennybuoy

/-!
A dense four-point line family admits simultaneous pruning of points and
selected generating anchors. The remaining sparsity estimate concerns this
single family with lower bounds on both types of incidence.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3

open EuclideanGeometry
open scoped Classical

-- The following pencil bound and its supporting lemmas are from the parent
-- reduction by @GlobalARB, credited there to @ubuwaits.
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

/-- Distinct lines through p use disjoint triples among the other points. -/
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
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

/-- The lines meeting the original anchors account for at most one pencil
per anchor. -/
private lemma anchor_lines_bound (T B : Finset ℝ²) (sub : B ⊆ T)
    (L : Finset (AffineSubspace ℝ ℝ²))
    (hL : ∀ M ∈ L, M ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (L.filter (fun M => ∃ a ∈ B, a ∈ M)).card ≤ B.card * T.card := by
  classical
  let through := fun a : ℝ² => L.filter (fun M => a ∈ M)
  have cover : L.filter (fun M => ∃ a ∈ B, a ∈ M) ⊆ B.biUnion through := by
    intro M hM
    obtain ⟨hML, a, haB, haM⟩ := Finset.mem_filter.mp hM
    exact Finset.mem_biUnion.mpr ⟨a, haB, Finset.mem_filter.mpr ⟨hML, haM⟩⟩
  calc
    _ ≤ (B.biUnion through).card := Finset.card_le_card cover
    _ ≤ ∑ a ∈ B, (through a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ B, T.card := Finset.sum_le_sum fun a ha => by
      have h := pencil_bound hL (sub ha)
      change 3 * (through a).card ≤ T.card - 1 at h
      omega
    _ = _ := by simp

/-- Prune an edge family and its witness sets simultaneously. One can maximize
the number of retained edges, scaled by the common factor below, plus a reward
of n per deleted vertex and n times the original anchor count per deleted anchor.
An edge survives when its vertices survive, and a vertex may survive only when
all of its witnesses survive. The total deletion reward is at most
`(C + 1) * n ^ 2`. Comparing with the full configuration gives the retained
edge count. Deleting a point loses only its incident edges. Deleting an anchor
and its dependent vertices loses only edges with a witness using that anchor.
The corresponding rewards give both degree bounds. -/
def H1 : Prop :=
  ∀ {α β γ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq γ],
    ∀ (P : Finset α) (B : Finset β) (E : Finset γ)
    (V : γ → Finset α) (W : α → Finset β) (n s C : ℕ),
    P.card ≤ n → B.card ^ 2 ≤ C * n →
    (∀ e ∈ E, V e ⊆ P) → (∀ p ∈ P, W p ⊆ B) →
    n ^ 2 ≤ 2 * s * E.card →
    ∃ Q A F, Q ⊆ P ∧ A ⊆ B ∧ F ⊆ E ∧
      (∀ e ∈ F, V e ⊆ Q) ∧ (∀ p ∈ Q, W p ⊆ A) ∧
      n ^ 2 ≤ 4 * s * F.card ∧
      (∀ p ∈ Q, n ≤ (4 * s * (C + 1)) * (F.filter fun e => p ∈ V e).card) ∧
      ∀ a ∈ A, n * B.card ≤ (4 * s * (C + 1)) *
        (F.filter fun e => ∃ p ∈ V e, a ∈ W p).card

/-- The remaining geometric bound is for a family of four-point lines in which
every participating point has large line degree and every retained anchor
occurs among the chosen witnesses on many distinct lines of that same family. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ T A Q : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
    A ⊆ T → Q ⊆ T \ A → A.card ^ 2 ≤ C * T.card →
    ∀ (W : ℝ² → Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²)),
      (∀ p ∈ Q, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] ∧ W p = {a, b, c, d}) →
      (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        T.filter (fun p => p ∈ L) ⊆ Q) →
      (∀ p ∈ Q, T.card ≤ (4 * s * (C + 1)) * (F.filter fun L => p ∈ L).card) →
      (∀ a ∈ A, T.card * A.card ≤ (4 * s * (C + 1)) *
        (F.filter fun L => ∃ p ∈ T.filter (fun p => p ∈ L), a ∈ W p).card) →
      4 * s * F.card < T.card ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R11.H2 := by
  classical
  intro prune sparse s C q hs
  obtain ⟨N, bound⟩ := sparse s C hs
  refine ⟨max N ((2 * s) ^ 2 * C), ?_⟩
  intro T B hsize cap sub budget gen _
  by_contra! dense
  let L := (four_lines_finite T).toFinset
  let P := T \ B
  let V := fun M : AffineSubspace ℝ ℝ² => T.filter (fun p => p ∈ M)
  let E := L.filter (fun M => ¬ ∃ a ∈ B, a ∈ M)
  have hL : ∀ M ∈ L, M ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun _ hM => (four_lines_finite T).mem_toFinset.mp hM
  have hVE : ∀ M ∈ E, V M ⊆ P := by
    intro M hM p hp
    obtain ⟨hpT, hpM⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_sdiff.mpr ⟨hpT, fun hpB =>
      (Finset.mem_filter.mp hM).2 ⟨p, hpB, hpM⟩⟩
  have anchor_small : (2 * s) * B.card ≤ T.card := by
    have hsize' : (2 * s) ^ 2 * C ≤ T.card := (le_max_right _ _).trans hsize
    have sq_le : ((2 * s) * B.card) ^ 2 ≤ T.card ^ 2 := calc
      _ = (2 * s) ^ 2 * B.card ^ 2 := by ring
      _ ≤ (2 * s) ^ 2 * (C * T.card) := Nat.mul_le_mul_left _ budget
      _ = ((2 * s) ^ 2 * C) * T.card := by ring
      _ ≤ T.card * T.card := Nat.mul_le_mul_right _ hsize'
      _ = _ := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp sq_le
  have hE : T.card ^ 2 ≤ 2 * s * E.card := by
    have split := Finset.card_filter_add_card_filter_not
      (s := L) (p := fun M => ∃ a ∈ B, a ∈ M)
    change (L.filter (fun M => ∃ a ∈ B, a ∈ M)).card + E.card = L.card at split
    rw [Set.ncard_eq_toFinset_card _ (four_lines_finite T)] at dense
    change T.card ^ 2 ≤ s * L.card at dense
    have cost : (2 * s) * (L.filter (fun M => ∃ a ∈ B, a ∈ M)).card ≤ T.card ^ 2 := calc
      _ ≤ (2 * s) * (B.card * T.card) := Nat.mul_le_mul_left _ (anchor_lines_bound T B sub L hL)
      _ = ((2 * s) * B.card) * T.card := by ring
      _ ≤ T.card ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right T.card anchor_small
    have scaled := congrArg ((2 * s) * ·) split
    rw [Nat.mul_add] at scaled
    have twice := Nat.mul_le_mul_left 2 dense
    rw [← Nat.mul_assoc] at twice
    omega
  have witnesses (p : ℝ²) : ∃ S : Finset ℝ², p ∉ P ∨
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] ∧ S = {a, b, c, d} := by
    by_cases hp : p ∈ P
    · obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h₁, h₂⟩ :=
        (gen p hpT).resolve_left hpB
      exact ⟨{a, b, c, d}, Or.inr ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h₁, h₂, rfl⟩⟩
    · exact ⟨∅, Or.inl hp⟩
  choose W hW using witnesses
  have hWB : ∀ p ∈ P, W p ⊆ B := by
    intro p hp
    obtain ⟨a, ha, b, hb, c, hc, d, hd, _, _, _, _, _, he⟩ := (hW p).resolve_left (not_not_intro hp)
    simp [he, Finset.insert_subset_iff, ha, hb, hc, hd]
  obtain ⟨Q, A, F, hQP, hAB, hFE, hFQ, hQA, hF, hpoints, hanchors⟩ :=
    prune P B E V W T.card s C (Finset.card_le_card Finset.sdiff_subset) budget hVE hWB hE
  have hAT := hAB.trans sub
  have hQTA : Q ⊆ T \ A := by
    intro p hp
    obtain ⟨hpT, hpB⟩ := Finset.mem_sdiff.mp (hQP hp)
    exact Finset.mem_sdiff.mpr ⟨hpT, fun ha => hpB (hAB ha)⟩
  have hcost : A.card ^ 2 ≤ C * T.card :=
    (Nat.pow_le_pow_left (Finset.card_le_card hAB) 2).trans budget
  have hwitness (p : ℝ²) (hp : p ∈ Q) :
      ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d] ∧ W p = {a, b, c, d} := by
    obtain ⟨a, _, b, _, c, _, d, _, hab, hcd, hne, h₁, h₂, he⟩ :=
      (hW p).resolve_left (not_not_intro (hQP hp))
    have inc : ({a, b, c, d} : Finset ℝ²) ⊆ A := he ▸ hQA p hp
    exact ⟨a, inc (by simp), b, inc (by simp), c, inc (by simp), d, inc (by simp),
      hab, hcd, hne, h₁, h₂, he⟩
  have hrich (M) (hM : M ∈ F) :
      M ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ V M ⊆ Q :=
    ⟨hL M (Finset.mem_filter.mp (hFE hM)).1, hFQ M hM⟩
  have hdeg (p) (hp : p ∈ Q) :
      T.card ≤ (4 * s * (C + 1)) * (F.filter fun M => p ∈ M).card := by
    have inclusion : (F.filter fun M => p ∈ V M) ⊆ (F.filter fun M => p ∈ M) := by
      intro M hM
      obtain ⟨hMF, hpV⟩ := Finset.mem_filter.mp hM
      exact Finset.mem_filter.mpr ⟨hMF, (Finset.mem_filter.mp hpV).2⟩
    exact (hpoints p hp).trans (Nat.mul_le_mul_left _ (Finset.card_le_card inclusion))
  refine (not_lt_of_ge hF) (bound T A Q ((le_max_left _ _).trans hsize)
    cap hAT hQTA hcost W F hwitness hrich hdeg ?_)
  intro a ha
  have retained := (Nat.mul_le_mul_left T.card (Finset.card_le_card hAB)).trans (hanchors a ha)
  refine retained.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro M hM
  simpa only [V, Finset.mem_filter] using hM

end OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R3
