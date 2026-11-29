import OMAReductions.R_Erdos101_erdos_101_R19

/-!
# Reduction of `Erdos101.erdos_101.R19.H2`: cubic density cutoff, non-vanishing signed area,
and rainbow tripartite rich-triangle extraction

Target `OMA.R_Erdos101_erdos_101_R19.H2` asks to show that in any sufficiently large five-free
planar point set `S ⊆ ℝ²`, the number of rich triangles (non-collinear 3-element subsets whose
three pairwise spanned lines are all 4-point lines of `S`) is `< c * |S|^3`.

We prove unconditionally:
1. Trivial cubic density cutoff (`six_mul_choose_three_lt_cube`):
   since every rich triangle is a 3-element subset of `S`, the count is at most `C(|S|, 3) < |S|^3 / 6`
   for all `1 ≤ |S|`. Consequently, `R19.H2` holds unconditionally whenever `1 / 6 ≤ c`.
2. Non-vanishing signed area (`det_ne_zero_of_not_collinear`):
   every non-collinear triple `{a, b, c}` satisfies the algebraic determinant condition
   `(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0`, and its three spanned lines
   `line[ℝ, a, b]`, `line[ℝ, b, c]`, `line[ℝ, c, a]` are pairwise distinct.

This splits `R19.H2` into:
- `H1`: rainbow tripartite extraction (averaging over 3-colorings `S → Fin 3`, exact factor
  `3! / 3^3 = 2 / 9`): any 3-uniform hypergraph `H ⊆ S.powersetCard 3` admits a tripartition
  `S = A ⊔ B ⊔ C` such that `2 * H.card ≤ 9 * |{(a, b, c) ∈ A × B × C : {a, b, c} ∈ H}|`.
- `H2`: tripartite rich-triangle sparsity for `0 < c < 1 / 6` on five-free tripartitions
  `S = A ⊔ B ⊔ C`, counting ordered non-degenerate signed-area triples `(a, b, c) ∈ A × B × C`
  whose three distinct sides are all 4-point lines of `A ∪ B ∪ C`.
-/

namespace OMA.R_Erdos101_erdos_101_R19_H2_R3

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R19
open scoped Classical Finset

/-- Rainbow tripartite extraction for 3-uniform hypergraphs: every `H ⊆ S.powersetCard 3` admits
a tripartition `S = A ⊔ B ⊔ C` capturing at least `2 / 9` of the triples of `H` as rainbow triples
`(a, b, c) ∈ A × B × C`. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ²) (H : Finset (Finset ℝ²)), H ⊆ S.powersetCard 3 →
    ∃ (A B C : Finset ℝ²),
      A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧
      A ∪ B ∪ C = S ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      2 * H.card ≤
        9 * ((A ×ˢ B ×ˢ C).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset ℝ²) ∈ H)).card

/-- Core: tripartite rich-triangle sparsity for `0 < c < 1 / 6` on five-free tripartitions
`S = A ⊔ B ⊔ C`, where each counted triple `(a, b, c) ∈ A × B × C` has nonzero signed area and
three distinct 4-point lines in `A ∪ B ∪ C`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 6 → ∃ N : ℕ,
    ∀ (A B C : Finset ℝ²),
      N ≤ A.card + B.card + C.card →
      Disjoint A B → Disjoint A C → Disjoint B C →
      NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) →
      (((A ×ˢ B ×ˢ C).filter (fun t =>
        (t.2.1 0 - t.1 0) * (t.2.2 1 - t.1 1) - (t.2.1 1 - t.1 1) * (t.2.2 0 - t.1 0) ≠ 0 ∧
        line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
        line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
        line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
        line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1])).card : ℝ) <
        (2 / 9 : ℝ) * c * ((A.card + B.card + C.card : ℕ) : ℝ) ^ 3

lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.choose_one_right, Nat.add_sub_cancel]
      ring

lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, mul_add, ih]
    have h2 := two_mul_choose_two n
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero => decide
      | succ k =>
        have h3 : 6 * (k + 2).choose 2 = 3 * (2 * (k + 2).choose 2) := by ring
        rw [h3, h2]
        have hk : k + 2 - 1 = k + 1 := by omega
        have hk2 : k + 2 - 2 = k := by omega
        have hk3 : k + 3 - 1 = k + 2 := by omega
        have hk4 : k + 3 - 2 = k + 1 := by omega
        rw [hk, hk2, hk3, hk4]
        ring

/-- Strict cubic bound: `6 * C(n, 3) < n ^ 3` for every `1 ≤ n`. -/
theorem six_mul_choose_three_lt_cube {n : ℕ} (hn : 1 ≤ n) : 6 * n.choose 3 < n ^ 3 := by
  rw [six_mul_choose_three]
  rcases eq_or_lt_of_le hn with rfl | h2
  · norm_num
  · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | h3
    · norm_num
    · have ha : n - 1 < n := by omega
      have hb : n - 2 < n := by omega
      have h1 : n * (n - 1) < n * n := Nat.mul_lt_mul_of_pos_left ha (by omega)
      have h2' : n * (n - 1) * (n - 2) < n * n * n :=
        Nat.mul_lt_mul'' h1 hb
      simpa [pow_three, mul_assoc] using h2'

/-- Non-collinear planar points have nonzero signed area (determinant). -/
theorem det_ne_zero_of_not_collinear {a b c : ℝ²}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0 := by
  intro hdet
  apply hnc
  by_cases hab : a = b
  · subst hab
    have heq : ({a, a, c} : Set ℝ²) = {a, c} := by ext x; simp
    rw [heq]
    exact collinear_pair ℝ a c
  · have hpos : 0 < (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 := by
      by_contra hle
      apply hab
      ext i; fin_cases i
      · exact (sub_eq_zero.mp (by nlinarith : b 0 - a 0 = 0)).symm
      · exact (sub_eq_zero.mp (by nlinarith : b 1 - a 1 = 0)).symm
    have hden : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := ne_of_gt hpos
    let t : ℝ := ((c 0 - a 0) * (b 0 - a 0) + (c 1 - a 1) * (b 1 - a 1)) /
      ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a, b - a, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨t, ?_⟩
      ext i; fin_cases i
      · change x 0 = t * (b 0 - a 0) + a 0
        dsimp only [t]
        field_simp [hden]
        linear_combination -(b 1 - a 1) * hdet
      · change x 1 = t * (b 1 - a 1) + a 1
        dsimp only [t]
        field_simp [hden]
        linear_combination (b 0 - a 0) * hdet

/-- Non-collinear points span three pairwise distinct lines. -/
theorem distinct_lines_of_not_collinear {a b c : ℝ²}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set ℝ²)) :
    line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
    line[ℝ, b, c] ≠ line[ℝ, c, a] ∧
    line[ℝ, c, a] ≠ line[ℝ, a, b] := by
  have hcol_of_mem : ∀ u v w : ℝ², w ∈ line[ℝ, u, v] → Collinear ℝ ({u, v, w} : Set ℝ²) := by
    intro u v w hw
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hw
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨u, v - u, fun x hx => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · refine ⟨t, ?_⟩
      rw [← ht, AffineMap.lineMap_apply, vsub_eq_sub]
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hc : c ∈ line[ℝ, a, b] := heq ▸ right_mem_affineSpan_pair ℝ b c
    exact hnc (hcol_of_mem a b c hc)
  · intro heq
    have ha : a ∈ line[ℝ, b, c] := heq ▸ right_mem_affineSpan_pair ℝ c a
    have hperm : ({b, c, a} : Set ℝ²) = {a, b, c} := by ext x; simp [or_comm, or_left_comm]
    exact hnc (hperm ▸ hcol_of_mem b c a ha)
  · intro heq
    have hb : b ∈ line[ℝ, c, a] := heq ▸ right_mem_affineSpan_pair ℝ a b
    have hperm : ({c, a, b} : Set ℝ²) = {a, b, c} := by ext x; simp [or_comm, or_left_comm]
    exact hnc (hperm ▸ hcol_of_mem c a b hb)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R19.H2 := by
  intro h1 h2 c hc
  by_cases hbig : 1 / 6 ≤ c
  · refine ⟨1, fun S hS _ => ?_⟩
    have hle_sub : ((S.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card ≤
        S.card.choose 3 := by
      calc _ ≤ (S.powersetCard 3).card := Finset.card_filter_le _ _
        _ = S.card.choose 3 := Finset.card_powersetCard 3 S
    have hlt_nat : 6 * ((S.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card <
        S.card ^ 3 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 6 hle_sub) (six_mul_choose_three_lt_cube hS)
    have hlt_real : (6 : ℝ) * (((S.powersetCard 3).filter (fun s : Finset ℝ² =>
        ¬ Collinear ℝ (s : Set ℝ²) ∧
        ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))).card : ℝ) <
        (S.card : ℝ) ^ 3 := by
      exact_mod_cast hlt_nat
    have hge_real : (1 / 6 : ℝ) * (S.card : ℝ) ^ 3 ≤ c * (S.card : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right hbig (by positivity)
    linarith
  · have hclt : c < 1 / 6 := not_le.mp hbig
    obtain ⟨N, hN⟩ := h2 c hc hclt
    refine ⟨N, fun S hS h5 => ?_⟩
    let H : Finset (Finset ℝ²) := (S.powersetCard 3).filter (fun s : Finset ℝ² =>
      ¬ Collinear ℝ (s : Set ℝ²) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → line[ℝ, x, y] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    obtain ⟨A, B, C, _, _, _, hABC, hAB, hAC, hBC, hrain⟩ :=
      h1 S H (Finset.filter_subset _ _)
    have hcard : A.card + B.card + C.card = S.card := by
      rw [← hABC]
      have hABC_disj : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
      rw [Finset.card_union_of_disjoint hABC_disj, Finset.card_union_of_disjoint hAB]
    have hsub :
        (A ×ˢ B ×ˢ C).filter (fun t => ({t.1, t.2.1, t.2.2} : Finset ℝ²) ∈ H) ⊆
        (A ×ˢ B ×ˢ C).filter (fun t =>
          (t.2.1 0 - t.1 0) * (t.2.2 1 - t.1 1) - (t.2.1 1 - t.1 1) * (t.2.2 0 - t.1 0) ≠ 0 ∧
          line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
          line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
          line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
          line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
          line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
          line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1]) := by
      intro t ht
      obtain ⟨htmem, htH⟩ := Finset.mem_filter.mp ht
      obtain ⟨haA, hbcMem⟩ := Finset.mem_product.mp htmem
      obtain ⟨hbB, hcC⟩ := Finset.mem_product.mp hbcMem
      have hab : t.1 ≠ t.2.1 := fun h => Finset.disjoint_left.mp hAB haA (h ▸ hbB)
      have hbc : t.2.1 ≠ t.2.2 := fun h => Finset.disjoint_left.mp hBC hbB (h ▸ hcC)
      have hca : t.2.2 ≠ t.1 := fun h => Finset.disjoint_left.mp hAC haA (h.symm ▸ hcC)
      obtain ⟨hnc, hlines⟩ := (Finset.mem_filter.mp htH).2
      have hcoe : (({t.1, t.2.1, t.2.2} : Finset ℝ²) : Set ℝ²) = {t.1, t.2.1, t.2.2} := by
        simp
      rw [hcoe] at hnc
      have hdet := det_ne_zero_of_not_collinear hnc
      obtain ⟨hl1, hl2, hl3⟩ := distinct_lines_of_not_collinear hnc
      refine Finset.mem_filter.mpr ⟨htmem, hdet, ?_, ?_, ?_, hl1, hl2, hl3⟩
      · rw [hABC]; exact hlines t.1 (by simp) t.2.1 (by simp) hab
      · rw [hABC]; exact hlines t.2.1 (by simp) t.2.2 (by simp) hbc
      · rw [hABC]; exact hlines t.2.2 (by simp) t.1 (by simp) hca
    have hcard_le := Finset.card_le_card hsub
    have h5' : NonCollinearFor 5 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) := by rwa [hABC]
    have hlt := hN A B C (hcard.symm ▸ hS) hAB hAC hBC h5'
    rw [hcard] at hlt
    have hrainR : (2 : ℝ) * (H.card : ℝ) ≤
        (9 : ℝ) * (((A ×ˢ B ×ˢ C).filter
          (fun t => ({t.1, t.2.1, t.2.2} : Finset ℝ²) ∈ H)).card : ℝ) := by
      exact_mod_cast hrain
    have hleR : (((A ×ˢ B ×ˢ C).filter
        (fun t => ({t.1, t.2.1, t.2.2} : Finset ℝ²) ∈ H)).card : ℝ) ≤
        (((A ×ˢ B ×ˢ C).filter (fun t =>
          (t.2.1 0 - t.1 0) * (t.2.2 1 - t.1 1) - (t.2.1 1 - t.1 1) * (t.2.2 0 - t.1 0) ≠ 0 ∧
          line[ℝ, t.1, t.2.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
          line[ℝ, t.2.1, t.2.2] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
          line[ℝ, t.2.2, t.1] ∈ linesWithPointsFor 4 ((A ∪ B ∪ C : Finset ℝ²) : Set ℝ²) ∧
          line[ℝ, t.1, t.2.1] ≠ line[ℝ, t.2.1, t.2.2] ∧
          line[ℝ, t.2.1, t.2.2] ≠ line[ℝ, t.2.2, t.1] ∧
          line[ℝ, t.2.2, t.1] ≠ line[ℝ, t.1, t.2.1])).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith

end OMA.R_Erdos101_erdos_101_R19_H2_R3
