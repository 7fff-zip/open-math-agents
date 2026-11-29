import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1

/-!
# Common ordinary secants from separated anchor sets

The points whose chosen support contains a fixed anchor lie on at most
one pencil line per other anchor, with at most two residual points per line.
Counting pairs inside these pencils discards at most four times the cube
of the anchor count. On the remaining lines the four supports are disjoint,
so an anchor colouring can separate their points into two ordinary secants.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Two-colour selection for four-point lines with small prescribed supports.
On each line, prescribing colours for the four disjoint supports
requires at most sixteen independent binary choices. -/
def H1 : Prop :=
  ∀ (U B : Finset ℝ²) (W : ℝ² → Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
    (∀ p ∈ U, (W p).Nonempty ∧ W p ⊆ B ∧ (W p).card ≤ 4) →
    (∀ L ∈ A, ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q)) →
    (∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) →
    ∃ D X : Bool → Finset ℝ²,
      Disjoint (D false) (D true) ∧ Disjoint (X false) (X true) ∧
      (∀ i, D i ⊆ B ∧ X i ⊆ U ∧ ∀ p ∈ X i, W p ⊆ D i) ∧
      ∃ F : Finset (AffineSubspace ℝ ℝ²), F ⊆ A ∧
        (∀ L ∈ F, ∀ i, L ∈ linesWithPointsFor 2 (X i : Set ℝ²)) ∧
        A.card ≤ 65536 * F.card

/-- Common ordinary secants of two disjoint one-round configurations.
Each side uses only anchors of its own colour to generate its points. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ T B : Finset ℝ²,
    N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → B.card ^ 2 ≤ 3 * T.card →
    (T.card ≤ 3 * ((((B ×ˢ B).filter (fun ab => ab.1 ≠ ab.2)).image
      (fun ab => line[ℝ, ab.1, ab.2])).filter
      (fun L => ((T \ B).filter (fun p => p ∈ L)).card = 2)).card) →
    ∀ D X : Bool → Finset ℝ²,
      Disjoint (D false) (D true) → Disjoint (X false) (X true) →
      (∀ i, D i ⊆ B ∧ X i ⊆ T \ B) →
      (∀ i, ∀ p ∈ X i, ∃ a ∈ D i, ∃ b ∈ D i, ∃ c ∈ D i, ∃ d ∈ D i,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
      ∀ F : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ F, ∀ i, L ∈ linesWithPointsFor 2 (X i : Set ℝ²)) →
        k * F.card < T.card ^ 2

lemma support_load {T B U : Finset ℝ²} {W : ℝ² → Finset ℝ²}
    (cap : NonCollinearFor 5 (T : Set ℝ²)) (sub : B ⊆ T) (res : U ⊆ T \ B)
    (partner : ∀ p ∈ U, ∀ a ∈ W p, ∃ b ∈ B, a ≠ b ∧ p ∈ line[ℝ, a, b])
    (a : ℝ²) (ha : a ∈ B) :
    (U.filter (fun p => a ∈ W p)).card ≤ 2 * B.card := by
  let fiber (b : ℝ²) := (T \ B).filter (fun p => p ∈ line[ℝ, a, b])
  have cover : U.filter (fun p => a ∈ W p) ⊆ (B.erase a).biUnion fiber := by
    intro p hp
    obtain ⟨hu, hw⟩ := Finset.mem_filter.mp hp
    obtain ⟨b, hb, ne, onLine⟩ := partner p hu a hw
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_erase.mpr ⟨ne.symm, hb⟩,
      Finset.mem_filter.mpr ⟨res hu, onLine⟩⟩
  calc
    _ ≤ ((B.erase a).biUnion fiber).card := Finset.card_le_card cover
    _ ≤ ∑ b ∈ B.erase a, (fiber b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ B.erase a, 2 := Finset.sum_le_sum fun b hb =>
      OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1.anchor_line_U_le_two cap sub ha
        (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm
    _ ≤ 2 * B.card := by
      simpa [mul_comm] using Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.erase_subset a B))

lemma remove_collisions {U B : Finset ℝ²} {W : ℝ² → Finset ℝ²}
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (small : ∀ p ∈ U, W p ⊆ B)
    (load : ∀ a ∈ B, (U.filter (fun p => a ∈ W p)).card ≤ 2 * B.card)
    (lines : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    ∃ G ⊆ A, A.card ≤ 4 * B.card ^ 3 + G.card ∧
      ∀ L ∈ G, ∀ p ∈ U, ∀ q ∈ U, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q) := by
  let fiber (a : ℝ²) := U.filter (fun p => a ∈ W p)
  let joins (a : ℝ²) := (fiber a ×ˢ fiber a).image (fun pq => line[ℝ, pq.1, pq.2])
  let bad := B.biUnion joins
  have cost : bad.card ≤ 4 * B.card ^ 3 := calc
    _ ≤ ∑ a ∈ B, (joins a).card := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ B, ((2 * B.card) * (2 * B.card)) := by
      apply Finset.sum_le_sum
      intro a ha
      apply Finset.card_image_le.trans
      rw [Finset.card_product]
      exact Nat.mul_le_mul (load a ha) (load a ha)
    _ = 4 * B.card ^ 3 := by simp; ring
  refine ⟨A \ bad, Finset.sdiff_subset, ?_, ?_⟩
  · have inc : A ⊆ bad ∪ (A \ bad) := by
      intro L hL
      by_cases h : L ∈ bad <;> simp [h, hL]
    exact (Finset.card_le_card inc).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right cost _))
  · intro L hL p hp q hq pq pl ql
    obtain ⟨mem, outside⟩ := Finset.mem_sdiff.mp hL
    apply Finset.disjoint_left.mpr
    intro a ap aq
    apply outside
    apply Finset.mem_biUnion.mpr
    refine ⟨a, small p hp ap, Finset.mem_image.mpr ⟨(p,q), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hp, ap⟩, Finset.mem_filter.mpr ⟨hq, aq⟩⟩, ?_⟩⟩
    obtain ⟨u, _, v, _, _, rfl⟩ := (lines L mem).1
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne pl ql pq

lemma absorb_collisions {n b s : ℕ} (budget : b ^ 2 ≤ 3 * n)
    (large : 3 * (96 * s) ^ 2 ≤ n) : 2 * (4 * s) * (4 * b ^ 3) ≤ n ^ 2 := by
  have hsq : (96 * s * b) ^ 2 ≤ n ^ 2 := calc
    _ = (96 * s) ^ 2 * b ^ 2 := mul_pow ..
    _ ≤ (96 * s) ^ 2 * (3 * n) := Nat.mul_le_mul_left _ budget
    _ = (3 * (96 * s) ^ 2) * n := by ring
    _ ≤ n ^ 2 := by simpa [sq] using Nat.mul_le_mul_right n large
  have hb : 96 * s * b ≤ n := by nlinarith
  calc
    _ = (32 * s * b) * b ^ 2 := by ring
    _ ≤ (32 * s * b) * (3 * n) := Nat.mul_le_mul_left _ budget
    _ = (96 * s * b) * n := by ring
    _ ≤ n ^ 2 := by simpa [sq] using Nat.mul_le_mul_right n hb

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1.H2 := by
  intro select sparse s hs
  let k := 2 * (4 * s) * 65536
  obtain ⟨N, bound⟩ := sparse k (by dsimp [k]; positivity)
  refine ⟨max N (3 * (96 * s) ^ 2), ?_⟩
  intro T B large cap sub budget gen sat U res A lines _degree
  have witnesses (p : ℝ²) (hp : p ∈ U) : ∃ w : Finset ℝ²,
      ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, w = {a,b,c,d} ∧
        a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧
        p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d] := by
    obtain ⟨mem, outside⟩ := Finset.mem_sdiff.mp (res hp)
    obtain ⟨a, ha, b, hb, c, hc, d, hd, rest⟩ := (gen p mem).resolve_left outside
    exact ⟨{a,b,c,d}, a, ha, b, hb, c, hc, d, hd, rfl, rest⟩
  let W (p : ℝ²) : Finset ℝ² := if hp : p ∈ U then (witnesses p hp).choose else ∅
  have hw (p : ℝ²) (hp : p ∈ U) := (witnesses p hp).choose_spec
  have chosen (p : ℝ²) (hp : p ∈ U) : W p = (witnesses p hp).choose := dif_pos hp
  have small (p : ℝ²) (hp : p ∈ U) : (W p).Nonempty ∧ W p ⊆ B ∧ (W p).card ≤ 4 := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, eqn, _⟩ := hw p hp
    rw [chosen p hp, eqn]
    refine ⟨⟨a, by simp⟩, ?_, Finset.card_le_four⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have partner (p : ℝ²) (hp : p ∈ U) (z : ℝ²) (hz : z ∈ W p) :
      ∃ y ∈ B, z ≠ y ∧ p ∈ line[ℝ,z,y] := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, eqn, ab, cd, _, l, r⟩ := hw p hp
    simp only [chosen p hp, eqn, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨b, hb, ab, l⟩
    · exact ⟨a, ha, ab.symm, by simpa [Set.pair_comm] using l⟩
    · exact ⟨d, hd, cd, r⟩
    · exact ⟨c, hc, cd.symm, by simpa [Set.pair_comm] using r⟩
  obtain ⟨G, subG, drop, clean⟩ := remove_collisions
    (fun p hp => (small p hp).2.1) (support_load cap sub res partner) lines
  obtain ⟨D, X, sepD, sepX, colors, F, _, secants, count⟩ :=
    select U B W G small clean (fun L hL => lines L (subG hL))
  have thin := bound T B ((le_max_left ..).trans large) cap sub budget sat D X sepD sepX
    (fun i => ⟨(colors i).1, (colors i).2.1.trans res⟩) (by
      intro i p hp
      obtain ⟨a, _, b, _, c, _, d, _, eqn, rest⟩ := hw p ((colors i).2.1 hp)
      have incl := (colors i).2.2 p hp
      rw [chosen p ((colors i).2.1 hp), eqn] at incl
      exact ⟨a, incl (by simp), b, incl (by simp), c, incl (by simp), d, incl (by simp), rest⟩)
    F secants
  have loss := absorb_collisions budget ((le_max_right ..).trans large)
  have countA := drop.trans (Nat.add_le_add_left count _)
  have doubled : 2 * ((4 * s) * A.card) < 2 * T.card ^ 2 := calc
    _ = (2 * (4 * s)) * A.card := (Nat.mul_assoc ..).symm
    _ ≤ (2 * (4 * s)) * (4 * B.card ^ 3 + 65536 * F.card) :=
      Nat.mul_le_mul_left _ countA
    _ = (2 * (4 * s)) * (4 * B.card ^ 3) + k * F.card := by dsimp [k]; ring
    _ < T.card ^ 2 + T.card ^ 2 := Nat.add_lt_add_of_le_of_lt loss thin
    _ = 2 * T.card ^ 2 := by ring
  omega

end OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R1
