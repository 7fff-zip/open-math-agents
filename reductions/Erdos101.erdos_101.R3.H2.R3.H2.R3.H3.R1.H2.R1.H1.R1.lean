import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1

/-!
Eliminate all non-`K₄` 4-tuples (`B`-hitting, collinear, or `W`-colliding on `line[y, z]`)
unconditionally from `Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R1.H1`:

For every 4-tuple `(v, x, y, z)` counted in the sum (`v, x ∈ V = T \ B`, `y, z ∈ L v x`,
`Disjoint (W y) (W z)`, `line[y, z] ∈ L₄(T)`):
1. **B-hitting `line[y, z]`** (`∃ a ∈ B, a ∈ line[y, z]`): since `y ≠ z` and `a ∉ {y, z}`,
   `z ∈ line[a, y]`, so by `line_cap` there are at most `4 * B.card * V.card` such pairs `(y, z)`,
   contributing at most `4 * B.card * T.card ^ 3`.
2. **Collinear `{v, y, z}` or `{x, y, z}`**: `z ∈ line[v, y]` or `z ∈ line[x, y]`, so by `line_cap`
   each `(v, x, y)` has at most `8` such `z`, contributing at most `8 * T.card ^ 3`.
3. **`W`-colliding `line[y, z]`** (`∃ p q ∈ V, p ≠ q ∧ p ∈ line[y, z] ∧ q ∈ line[y, z] ∧ ¬ Disjoint (W p) (W q)`):
   `line[y, z] = line[p, q]`, so by `line_cap` and `collision_pairs` there are at most
   `16 * (16 * V.card * B.card) = 256 * B.card * V.card` such pairs `(y, z)`, contributing at most
   `256 * B.card * T.card ^ 3`.
4. All three error sums are bounded by `T.card ^ 4 / (2 * c ^ 2)` for `N` sufficiently large
   (using `B.card ^ 2 ≤ C * T.card`). Every surviving 4-tuple `(v, x, y, z)` forms a full `K₄`
   clique in `Δ` (`{v, y, z} ∈ Δ` and `{x, y, z} ∈ Δ`), which we split by the slope-product sign of
   `(y, z)` (`0 ≤ (y 1 - z 1) * (y 0 - z 0)` in `H1` vs `< 0` in `H2`).
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R1

open Finset EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1
open scoped Classical

private lemma line_eq_of_mem_of_ne {p q a b : ℝ²} (hpq : p ≠ q) (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle1 : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact ha
    · rw [hx]; exact hb
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p, q -ᵥ p, ?_⟩
    intro x hx
    have hmem : x ∈ line[ℝ, p, q] := by
      rcases hx with hx | hx | hx | hx
      · rw [hx]; exact left_mem_affineSpan_pair ℝ p q
      · rw [hx]; exact right_mem_affineSpan_pair ℝ p q
      · rw [hx]; exact ha
      · rw [Set.mem_singleton_iff.mp hx]; exact hb
    obtain ⟨u, hu⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    exact ⟨u, hu.symm⟩
  have hle2 : line[ℝ, p, q] ≤ line[ℝ, a, b] := by
    rw [affineSpan_le]
    intro x hx
    have hx4 : x ∈ ({p, q, a, b} : Set ℝ²) := by
      rcases hx with hx | hx
      · simp [hx]
      · simp [Set.mem_singleton_iff.mp hx]
    exact Collinear.mem_affineSpan_of_mem_of_ne hcol (by simp) (by simp) hx4 hab
  exact le_antisymm hle1 hle2

private lemma card_hitting_B_pairs {T B : Finset ℝ²} (cap : NonCollinearFor 5 (T : Set ℝ²)) :
    let V := T \ B
    ((V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧ ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2])).card ≤
      4 * B.card * V.card := by
  intro V
  let S := (V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧ ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2])
  let U := (B ×ˢ V).biUnion (fun ay =>
    (T.filter (fun z => z ∈ line[ℝ, ay.1, ay.2])).image (fun z => (ay.2, z)))
  have hsub : S ⊆ U := by
    intro yz hyz
    obtain ⟨hyzV, hne, a, haB, hal⟩ := mem_filter.mp hyz
    obtain ⟨hyV, hzV⟩ := mem_product.mp hyzV
    have ha_ne_y : a ≠ yz.1 := fun h => (mem_sdiff.mp hyV).2 (h ▸ haB)
    have hline : line[ℝ, a, yz.1] = line[ℝ, yz.1, yz.2] :=
      line_eq_of_mem_of_ne hne ha_ne_y hal (left_mem_affineSpan_pair ℝ yz.1 yz.2)
    have hz_mem : yz.2 ∈ line[ℝ, a, yz.1] := by
      rw [hline]; exact right_mem_affineSpan_pair ℝ yz.1 yz.2
    exact mem_biUnion.mpr ⟨(a, yz.1), mem_product.mpr ⟨haB, hyV⟩,
      mem_image.mpr ⟨yz.2, mem_filter.mpr ⟨(mem_sdiff.mp hzV).1, hz_mem⟩, rfl⟩⟩
  calc S.card ≤ U.card := card_le_card hsub
    _ ≤ ∑ ay ∈ B ×ˢ V, ((T.filter (fun z => z ∈ line[ℝ, ay.1, ay.2])).image (fun z => (ay.2, z))).card :=
        card_biUnion_le
    _ ≤ ∑ ay ∈ B ×ˢ V, 4 := by
        apply sum_le_sum
        intro ay _
        exact card_image_le.trans (line_cap T cap ay.1 ay.2)
    _ = 4 * B.card * V.card := by
        simp only [sum_const, card_product, smul_eq_mul]; ring

private lemma card_colliding_line_pairs {T B : Finset ℝ²} {W : ℝ² → Finset ℝ²}
    (cap : NonCollinearFor 5 (T : Set ℝ²))
    (hW : ∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
      W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) :
    let V := T \ B
    ((V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧
      ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
        ¬ Disjoint (W p) (W q))).card ≤
      256 * B.card * V.card := by
  intro V
  let Cpairs := (V ×ˢ V).filter (fun pq => ¬ Disjoint (W pq.1) (W pq.2))
  have hcover : ∀ q ∈ T \ B, ∀ a ∈ W q, ∃ b ∈ B, q ∈ line[ℝ, a, b] := by
    intro q hq a ha
    obtain ⟨_, a0, ha0, b0, hb0, c1, hc1, d0, hd0, hWeq, _, _, _, hq1, hq2⟩ := hW q hq
    rw [hWeq] at ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨b0, hb0, hq1⟩
    · exact ⟨a0, ha0, by rw [Set.pair_comm]; exact hq1⟩
    · exact ⟨d0, hd0, hq2⟩
    · exact ⟨c1, hc1, by rw [Set.pair_comm]; exact hq2⟩
  have hCcard : Cpairs.card ≤ V.card * (16 * B.card) :=
    collision_pairs T B W cap (fun p hp => (hW p hp).1) hcover
  let S := (V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧
    ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
      ¬ Disjoint (W p) (W q))
  let U := Cpairs.biUnion (fun pq =>
    (T.filter (fun y => y ∈ line[ℝ, pq.1, pq.2])) ×ˢ (T.filter (fun z => z ∈ line[ℝ, pq.1, pq.2])))
  have hsub : S ⊆ U := by
    intro yz hyz
    obtain ⟨hyzV, hne, p, hpV, q, hqV, hpq, hpl, hql, hnd⟩ := mem_filter.mp hyz
    obtain ⟨hyV, hzV⟩ := mem_product.mp hyzV
    have hline : line[ℝ, p, q] = line[ℝ, yz.1, yz.2] := line_eq_of_mem_of_ne hne hpq hpl hql
    have hy_mem : yz.1 ∈ line[ℝ, p, q] := by rw [hline]; exact left_mem_affineSpan_pair ℝ yz.1 yz.2
    have hz_mem : yz.2 ∈ line[ℝ, p, q] := by rw [hline]; exact right_mem_affineSpan_pair ℝ yz.1 yz.2
    exact mem_biUnion.mpr ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨hpV, hqV⟩, hnd⟩,
      mem_product.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hyV).1, hy_mem⟩,
        mem_filter.mpr ⟨(mem_sdiff.mp hzV).1, hz_mem⟩⟩⟩
  calc S.card ≤ U.card := card_le_card hsub
    _ ≤ ∑ pq ∈ Cpairs,
          ((T.filter (fun y => y ∈ line[ℝ, pq.1, pq.2])) ×ˢ
            (T.filter (fun z => z ∈ line[ℝ, pq.1, pq.2]))).card := card_biUnion_le
    _ ≤ ∑ _pq ∈ Cpairs, 16 := by
        apply sum_le_sum
        intro pq _
        rw [card_product]
        have h4 := line_cap T cap pq.1 pq.2
        exact Nat.mul_le_mul h4 h4
    _ = Cpairs.card * 16 := by simp [sum_const]
    _ ≤ (V.card * (16 * B.card)) * 16 := Nat.mul_le_mul_right 16 hCcard
    _ = 256 * B.card * V.card := by ring

private lemma mk_mem_delta {T B : Finset ℝ²} {W : ℝ² → Finset ℝ²} {u y z : ℝ²}
    (huV : u ∈ T \ B) (hyV : y ∈ T \ B) (hzV : z ∈ T \ B)
    (huy : u ≠ y) (huz : u ≠ z) (hyz : y ≠ z)
    (hncol : ¬ Collinear ℝ ({u, y, z} : Set ℝ²))
    (h1 : line[ℝ, u, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, u, y]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ line[ℝ, u, y] → q ∈ line[ℝ, u, y] → Disjoint (W p) (W q)))
    (h2 : line[ℝ, u, z] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, u, z]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ line[ℝ, u, z] → q ∈ line[ℝ, u, z] → Disjoint (W p) (W q)))
    (h3 : line[ℝ, y, z] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
      (∀ a ∈ B, a ∉ line[ℝ, y, z]) ∧
      (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ line[ℝ, y, z] → q ∈ line[ℝ, y, z] → Disjoint (W p) (W q))) :
    ({u, y, z} : Finset ℝ²) ∈ ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b →
        line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ c ∈ B, c ∉ line[ℝ, a, b]) ∧
        (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
          p ∈ line[ℝ, a, b] → q ∈ line[ℝ, a, b] → Disjoint (W p) (W q))) := by
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  · rw [card_insert_of_notMem (by simp [huy, huz]), card_pair hyz]
  · simpa [coe_insert, coe_singleton] using hncol
  · intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact h1
    · exact h2
    · simpa [Set.pair_comm] using h1
    · exact absurd rfl hab
    · exact h3
    · simpa [Set.pair_comm] using h2
    · simpa [Set.pair_comm] using h3
    · exact absurd rfl hab

def H1 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        let V := T \ B
        let L (v x : ℝ²) := V.filter (fun y => {v, x, y} ∈ Δ)
        let E (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz => Disjoint (W yz.1) (W yz.2))
        c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, ((E v x).filter (fun yz =>
          {v, yz.1, yz.2} ∈ Δ ∧ {x, yz.1, yz.2} ∈ Δ ∧
          0 ≤ (yz.1 1 - yz.2 1) * (yz.1 0 - yz.2 0))).card) ≤ T.card ^ 4

def H2 : Prop :=
  ∀ c C : ℕ, 0 < c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (5 ≤ T.card → (linesWithPointsFor 4 (T : Set ℝ²)).ncard ≤
        (linesWithPointsFor 2 (T : Set ℝ²)).ncard) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card →
      K * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard →
      ∀ W : ℝ² → Finset ℝ²,
        (∀ p ∈ T \ B, (W p).card = 4 ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c₁ ∈ B, ∃ d ∈ B,
          W p = {a, b, c₁, d} ∧ a ≠ b ∧ c₁ ≠ d ∧
          line[ℝ, a, b] ≠ line[ℝ, c₁, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c₁, d]) →
        let Δ := ((T \ B).powersetCard 3).filter (fun s : Finset ℝ² =>
          ¬ Collinear ℝ (s : Set ℝ²) ∧
          ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
            line[ℝ, x, y] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
            (∀ a ∈ B, a ∉ line[ℝ, x, y]) ∧
            (∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q →
              p ∈ line[ℝ, x, y] → q ∈ line[ℝ, x, y] → Disjoint (W p) (W q)))
        let V := T \ B
        let L (v x : ℝ²) := V.filter (fun y => {v, x, y} ∈ Δ)
        let E (v x : ℝ²) := ((L v x) ×ˢ (L v x)).filter (fun yz => Disjoint (W yz.1) (W yz.2))
        c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, ((E v x).filter (fun yz =>
          {v, yz.1, yz.2} ∈ Δ ∧ {x, yz.1, yz.2} ∈ Δ ∧
          (yz.1 1 - yz.2 1) * (yz.1 0 - yz.2 0) < 0)).card) ≤ T.card ^ 4

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 c C hc
  obtain ⟨K1, N1, hN1⟩ := h1 (2 * c) C (by omega)
  obtain ⟨K2, N2, hN2⟩ := h2 (2 * c) C (by omega)
  let Nerr := max (32 * c ^ 2) (1040 ^ 2 * c ^ 4 * C)
  refine ⟨max K1 K2, max Nerr (max N1 N2), ?_⟩
  intro T B hTN hcap h42 hBT hBC hK W hW Δ V L E
  have hT_err : Nerr ≤ T.card := le_trans (le_max_left _ _) hTN
  have hT_N1 : N1 ≤ T.card := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTN
  have hT_N2 : N2 ≤ T.card := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTN
  have hK1 : K1 * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_left K1 K2)) hK
  have hK2 : K2 * T.card < (linesWithPointsFor 2 (T : Set ℝ²)).ncard :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_max_right K1 K2)) hK
  have hS1 : (2 * c) ^ 2 * (∑ v ∈ V, ∑ x ∈ V, ((E v x).filter (fun yz =>
      {v, yz.1, yz.2} ∈ Δ ∧ {x, yz.1, yz.2} ∈ Δ ∧
      0 ≤ (yz.1 1 - yz.2 1) * (yz.1 0 - yz.2 0))).card) ≤ T.card ^ 4 :=
    hN1 T B hT_N1 hcap h42 hBT hBC hK1 W hW
  have hS2 : (2 * c) ^ 2 * (∑ v ∈ V, ∑ x ∈ V, ((E v x).filter (fun yz =>
      {v, yz.1, yz.2} ∈ Δ ∧ {x, yz.1, yz.2} ∈ Δ ∧
      (yz.1 1 - yz.2 1) * (yz.1 0 - yz.2 0) < 0)).card) ≤ T.card ^ 4 :=
    hN2 T B hT_N2 hcap h42 hBT hBC hK2 W hW
  let SB_pairs := (V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧ ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2])
  let SC_pairs := (V ×ˢ V).filter (fun yz => yz.1 ≠ yz.2 ∧
    ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧ q ∈ line[ℝ, yz.1, yz.2] ∧
      ¬ Disjoint (W p) (W q))
  have hSB_card : SB_pairs.card ≤ 4 * B.card * V.card := card_hitting_B_pairs hcap
  have hSC_card : SC_pairs.card ≤ 256 * B.card * V.card := card_colliding_line_pairs hcap hW
  have hV_le_T : V.card ≤ T.card := card_le_card sdiff_subset
  let F_tot (v x : ℝ²) := (E v x).filter (fun yz => line[ℝ, yz.1, yz.2] ∈ linesWithPointsFor 4 (T : Set ℝ²))
  let F_col (v x : ℝ²) := (E v x).filter (fun yz =>
    Collinear ℝ ({v, yz.1, yz.2} : Set ℝ²) ∨ Collinear ℝ ({x, yz.1, yz.2} : Set ℝ²))
  let F1 (v x : ℝ²) := (E v x).filter (fun yz =>
    {v, yz.1, yz.2} ∈ Δ ∧ {x, yz.1, yz.2} ∈ Δ ∧ 0 ≤ (yz.1 1 - yz.2 1) * (yz.1 0 - yz.2 0))
  let F2 (v x : ℝ²) := (E v x).filter (fun yz =>
    {v, yz.1, yz.2} ∈ Δ ∧ {x, yz.1, yz.2} ∈ Δ ∧ (yz.1 1 - yz.2 1) * (yz.1 0 - yz.2 0) < 0)
  have hcol_vx : ∀ v ∈ V, ∀ x ∈ V, (F_col v x).card ≤ 8 * V.card := by
    intro v hv x hx
    let U := V.biUnion (fun y =>
      ((T.filter (fun z => z ∈ line[ℝ, v, y])) ∪ (T.filter (fun z => z ∈ line[ℝ, x, y]))).image
        (fun z => (y, z)))
    have hsub : F_col v x ⊆ U := by
      intro yz hyz
      obtain ⟨hE, hcol⟩ := mem_filter.mp hyz
      obtain ⟨hLprod, _⟩ := mem_filter.mp hE
      obtain ⟨hyL, hzL⟩ := mem_product.mp hLprod
      obtain ⟨hyV, hyΔ⟩ := mem_filter.mp hyL
      obtain ⟨hzV, _⟩ := mem_filter.mp hzL
      have hcard3 : ({v, x, yz.1} : Finset ℝ²).card = 3 := (mem_powersetCard.mp (mem_filter.mp hyΔ).1).2
      have hvy : v ≠ yz.1 := by
        intro heq; rw [heq] at hcard3
        have : ({yz.1, x, yz.1} : Finset ℝ²).card ≤ 2 := by
          have : ({yz.1, x, yz.1} : Finset ℝ²) = {yz.1, x} := by ext p; simp [or_comm]
          rw [this]; exact card_le_two
        omega
      have hxy : x ≠ yz.1 := by
        intro heq; rw [heq] at hcard3
        have : ({v, yz.1, yz.1} : Finset ℝ²).card ≤ 2 := by
          have : ({v, yz.1, yz.1} : Finset ℝ²) = {v, yz.1} := by ext p; simp
          rw [this]; exact card_le_two
        omega
      refine mem_biUnion.mpr ⟨yz.1, hyV, mem_image.mpr ⟨yz.2, ?_, rfl⟩⟩
      rcases hcol with hcv | hcx
      · apply mem_union_left
        exact mem_filter.mpr ⟨(mem_sdiff.mp hzV).1,
          Collinear.mem_affineSpan_of_mem_of_ne hcv (by simp) (by simp) (by simp) hvy⟩
      · apply mem_union_right
        exact mem_filter.mpr ⟨(mem_sdiff.mp hzV).1,
          Collinear.mem_affineSpan_of_mem_of_ne hcx (by simp) (by simp) (by simp) hxy⟩
    calc (F_col v x).card ≤ U.card := card_le_card hsub
      _ ≤ ∑ y ∈ V, (((T.filter (fun z => z ∈ line[ℝ, v, y])) ∪
            (T.filter (fun z => z ∈ line[ℝ, x, y]))).image (fun z => (y, z))).card := card_biUnion_le
      _ ≤ ∑ _y ∈ V, 8 := by
          apply sum_le_sum
          intro y _
          calc (((T.filter (fun z => z ∈ line[ℝ, v, y])) ∪
                  (T.filter (fun z => z ∈ line[ℝ, x, y]))).image (fun z => (y, z))).card
              ≤ ((T.filter (fun z => z ∈ line[ℝ, v, y])) ∪
                  (T.filter (fun z => z ∈ line[ℝ, x, y]))).card := card_image_le
            _ ≤ (T.filter (fun z => z ∈ line[ℝ, v, y])).card +
                  (T.filter (fun z => z ∈ line[ℝ, x, y])).card := card_union_le _ _
            _ ≤ 4 + 4 := Nat.add_le_add (line_cap T hcap v y) (line_cap T hcap x y)
      _ = 8 * V.card := by simp [sum_const, mul_comm]
  have hsplit_vx : ∀ v ∈ V, ∀ x ∈ V,
      (F_tot v x).card ≤ SB_pairs.card + SC_pairs.card + (F_col v x).card +
        (F1 v x).card + (F2 v x).card := by
    intro v hv x hx
    have hsub : F_tot v x ⊆ (SB_pairs ∪ SC_pairs) ∪ (F_col v x ∪ (F1 v x ∪ F2 v x)) := by
      intro yz hyz
      obtain ⟨hE, hl4⟩ := mem_filter.mp hyz
      obtain ⟨hLprod, hdisjW⟩ := mem_filter.mp hE
      obtain ⟨hyL, hzL⟩ := mem_product.mp hLprod
      obtain ⟨hyV, hyΔ⟩ := mem_filter.mp hyL
      obtain ⟨hzV, hzΔ⟩ := mem_filter.mp hzL
      have hyz_ne : yz.1 ≠ yz.2 := by
        intro heq
        rw [heq] at hdisjW
        have hW4 := (hW yz.2 hzV).1
        have hemp : W yz.2 = ∅ := Disjoint.eq_bot_of_self hdisjW
        simp [hemp] at hW4
      by_cases hhitB : ∃ a ∈ B, a ∈ line[ℝ, yz.1, yz.2]
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
          ⟨mem_product.mpr ⟨hyV, hzV⟩, hyz_ne, hhitB⟩))
      · by_cases hcollW : ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ p ∈ line[ℝ, yz.1, yz.2] ∧
            q ∈ line[ℝ, yz.1, yz.2] ∧ ¬ Disjoint (W p) (W q)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
            ⟨mem_product.mpr ⟨hyV, hzV⟩, hyz_ne, hcollW⟩))
        · by_cases hcol : Collinear ℝ ({v, yz.1, yz.2} : Set ℝ²) ∨
              Collinear ℝ ({x, yz.1, yz.2} : Set ℝ²)
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hE, hcol⟩))
          · push Not at hhitB hcollW hcol
            have hvy_card : ({v, x, yz.1} : Finset ℝ²).card = 3 :=
              (mem_powersetCard.mp (mem_filter.mp hyΔ).1).2
            have hvz_card : ({v, x, yz.2} : Finset ℝ²).card = 3 :=
              (mem_powersetCard.mp (mem_filter.mp hzΔ).1).2
            have hvy_ne : v ≠ yz.1 := by
              intro heq; rw [heq] at hvy_card
              have : ({yz.1, x, yz.1} : Finset ℝ²) = {yz.1, x} := by ext p; simp [or_comm]
              rw [this] at hvy_card; have := card_le_two (a := yz.1) (b := x); omega
            have hxy_ne : x ≠ yz.1 := by
              intro heq; rw [heq] at hvy_card
              have : ({v, yz.1, yz.1} : Finset ℝ²) = {v, yz.1} := by ext p; simp
              rw [this] at hvy_card; have := card_le_two (a := v) (b := yz.1); omega
            have hvz_ne : v ≠ yz.2 := by
              intro heq; rw [heq] at hvz_card
              have : ({yz.2, x, yz.2} : Finset ℝ²) = {yz.2, x} := by ext p; simp [or_comm]
              rw [this] at hvz_card; have := card_le_two (a := yz.2) (b := x); omega
            have hxz_ne : x ≠ yz.2 := by
              intro heq; rw [heq] at hvz_card
              have : ({v, yz.2, yz.2} : Finset ℝ²) = {v, yz.2} := by ext p; simp
              rw [this] at hvz_card; have := card_le_two (a := v) (b := yz.2); omega
            have hyΔ_prop := (mem_filter.mp hyΔ).2.2
            have hzΔ_prop := (mem_filter.mp hzΔ).2.2
            have hvy_p := hyΔ_prop v (by simp) yz.1 (by simp) hvy_ne
            have hxy_p := hyΔ_prop x (by simp) yz.1 (by simp) hxy_ne
            have hvz_p := hzΔ_prop v (by simp) yz.2 (by simp) hvz_ne
            have hxz_p := hzΔ_prop x (by simp) yz.2 (by simp) hxz_ne
            have hyz_p := And.intro hl4 (And.intro hhitB
              (fun p hp q hq hpq hpl hql => hcollW p hp q hq hpq hpl hql))
            have hvyz_Δ : {v, yz.1, yz.2} ∈ Δ :=
              mk_mem_delta hv hyV hzV hvy_ne hvz_ne hyz_ne hcol.1 hvy_p hvz_p hyz_p
            have hxyz_Δ : {x, yz.1, yz.2} ∈ Δ :=
              mk_mem_delta hx hyV hzV hxy_ne hxz_ne hyz_ne hcol.2 hxy_p hxz_p hyz_p
            by_cases hsign : 0 ≤ (yz.1 1 - yz.2 1) * (yz.1 0 - yz.2 0)
            · exact mem_union_right _ (mem_union_right _ (mem_union_left _
                (mem_filter.mpr ⟨hE, hvyz_Δ, hxyz_Δ, hsign⟩)))
            · exact mem_union_right _ (mem_union_right _ (mem_union_right _
                (mem_filter.mpr ⟨hE, hvyz_Δ, hxyz_Δ, lt_of_not_ge hsign⟩)))
    have h1 := card_le_card hsub
    have h2 := card_union_le (SB_pairs ∪ SC_pairs) (F_col v x ∪ (F1 v x ∪ F2 v x))
    have h3 := card_union_le SB_pairs SC_pairs
    have h4 := card_union_le (F_col v x) (F1 v x ∪ F2 v x)
    have h5 := card_union_le (F1 v x) (F2 v x)
    omega
  have hsum_tot :
      ∑ v ∈ V, ∑ x ∈ V, (F_tot v x).card ≤
      V.card ^ 2 * (SB_pairs.card + SC_pairs.card + 8 * V.card) +
      (∑ v ∈ V, ∑ x ∈ V, (F1 v x).card) + (∑ v ∈ V, ∑ x ∈ V, (F2 v x).card) := by
    have h1 : ∑ v ∈ V, ∑ x ∈ V, (F_tot v x).card ≤
        ∑ v ∈ V, ∑ x ∈ V, (SB_pairs.card + SC_pairs.card + 8 * V.card +
          (F1 v x).card + (F2 v x).card) := by
      apply sum_le_sum; intro v hv
      apply sum_le_sum; intro x hx
      have := hsplit_vx v hv x hx
      have := hcol_vx v hv x hx
      omega
    simp only [sum_add_distrib, sum_const, smul_eq_mul] at h1
    have hconst_sum :
        V.card * (V.card * SB_pairs.card) + V.card * (V.card * SC_pairs.card) +
          V.card * (V.card * (8 * V.card)) =
        V.card ^ 2 * (SB_pairs.card + SC_pairs.card + 8 * V.card) := by ring
    omega
  have herr_B : 4 * c ^ 2 * (V.card ^ 2 * (SB_pairs.card + SC_pairs.card)) ≤ T.card ^ 4 := by
    have hle : V.card ^ 2 * (SB_pairs.card + SC_pairs.card) ≤ 260 * B.card * T.card ^ 3 := by
      have h1 : SB_pairs.card + SC_pairs.card ≤ 260 * B.card * V.card := by
        calc SB_pairs.card + SC_pairs.card
            ≤ 4 * B.card * V.card + 256 * B.card * V.card := Nat.add_le_add hSB_card hSC_card
          _ = 260 * B.card * V.card := by ring
      have hV3 : V.card ^ 3 ≤ T.card ^ 3 := Nat.pow_le_pow_left hV_le_T 3
      calc V.card ^ 2 * (SB_pairs.card + SC_pairs.card)
          ≤ V.card ^ 2 * (260 * B.card * V.card) := Nat.mul_le_mul_left _ h1
        _ = 260 * B.card * V.card ^ 3 := by ring
        _ ≤ 260 * B.card * T.card ^ 3 := Nat.mul_le_mul_left _ hV3
    have hsq : (4 * c ^ 2 * (260 * B.card * T.card ^ 3)) ^ 2 ≤ (T.card ^ 4) ^ 2 := by
      have hT_C : 1040 ^ 2 * c ^ 4 * C ≤ T.card := le_trans (le_max_right _ _) hT_err
      calc (4 * c ^ 2 * (260 * B.card * T.card ^ 3)) ^ 2
          = (1040 ^ 2 * c ^ 4) * B.card ^ 2 * T.card ^ 6 := by ring
        _ ≤ (1040 ^ 2 * c ^ 4) * (C * T.card) * T.card ^ 6 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hBC)
        _ = (1040 ^ 2 * c ^ 4 * C) * T.card ^ 7 := by ring
        _ ≤ T.card * T.card ^ 7 := Nat.mul_le_mul_right _ hT_C
        _ = (T.card ^ 4) ^ 2 := by ring
    have hlin : 4 * c ^ 2 * (260 * B.card * T.card ^ 3) ≤ T.card ^ 4 := by
      by_contra hlt
      have : (T.card ^ 4) ^ 2 < (4 * c ^ 2 * (260 * B.card * T.card ^ 3)) ^ 2 :=
        Nat.pow_lt_pow_left (by omega) (by decide)
      omega
    exact le_trans (Nat.mul_le_mul_left _ hle) hlin
  have herr_col : 4 * c ^ 2 * (V.card ^ 2 * (8 * V.card)) ≤ T.card ^ 4 := by
    have hT_32 : 32 * c ^ 2 ≤ T.card := le_trans (le_max_left _ _) hT_err
    have hV3 : V.card ^ 3 ≤ T.card ^ 3 := Nat.pow_le_pow_left hV_le_T 3
    calc 4 * c ^ 2 * (V.card ^ 2 * (8 * V.card))
        = (32 * c ^ 2) * V.card ^ 3 := by ring
      _ ≤ (32 * c ^ 2) * T.card ^ 3 := Nat.mul_le_mul_left _ hV3
      _ ≤ T.card * T.card ^ 3 := Nat.mul_le_mul_right _ hT_32
      _ = T.card ^ 4 := by ring
  have hS1' : 4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (F1 v x).card) ≤ T.card ^ 4 := by
    have : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
    rwa [← this]
  have hS2' : 4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (F2 v x).card) ≤ T.card ^ 4 := by
    have : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
    rwa [← this]
  have h4_tot : 4 * (c ^ 2 * ∑ v ∈ V, ∑ x ∈ V, (F_tot v x).card) ≤ 4 * T.card ^ 4 := by
    calc 4 * (c ^ 2 * ∑ v ∈ V, ∑ x ∈ V, (F_tot v x).card)
        = 4 * c ^ 2 * ∑ v ∈ V, ∑ x ∈ V, (F_tot v x).card := by ring
      _ ≤ 4 * c ^ 2 * (V.card ^ 2 * (SB_pairs.card + SC_pairs.card + 8 * V.card) +
            (∑ v ∈ V, ∑ x ∈ V, (F1 v x).card) + (∑ v ∈ V, ∑ x ∈ V, (F2 v x).card)) :=
          Nat.mul_le_mul_left _ hsum_tot
      _ = 4 * c ^ 2 * (V.card ^ 2 * (SB_pairs.card + SC_pairs.card)) +
            4 * c ^ 2 * (V.card ^ 2 * (8 * V.card)) +
            4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (F1 v x).card) +
            4 * c ^ 2 * (∑ v ∈ V, ∑ x ∈ V, (F2 v x).card) := by ring
      _ ≤ T.card ^ 4 + T.card ^ 4 + T.card ^ 4 + T.card ^ 4 :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add herr_B herr_col) hS1') hS2'
      _ = 4 * T.card ^ 4 := by ring
  exact Nat.le_of_mul_le_mul_left h4_tot (by decide)

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R1_H1_R1
