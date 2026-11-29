import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3

/-!
Close `1 / 12 ≤ μ`, extract the `12 * T₁.card ≤ S.card * (S.card - 1)` packing bound and linear
color-class bounds, and split `Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R2.H2.R3.H2` on the sign of
`(a e : ℝ)`:

1. Since `e ↦ line[ℝ, e.1, e.2.1]` is injective on `T₁` and each image line lies in
   `linesWithPointsFor 4 (S : Set ℝ²)`, the `4 * 3 = 12` ordered pairs of distinct `S`-points on
   each line are pairwise disjoint subsets of `S.offDiag`, giving `12 * T₁.card ≤ S.card * (S.card - 1)`.
   This closes `1 / 12 ≤ μ` unconditionally for `S.card ≥ 1`.
2. Split on `(∀ e ∈ T₁, 0 < (a e : ℝ)) ∨ (∀ e ∈ T₁, (a e : ℝ) < 0)`, simplifying `Real.log |(a e : ℝ)|`:
   - `H1`: `0 < (a e : ℝ)` for all `e ∈ T₁`, with target `Real.log (a e : ℝ) = ψ e.1 - ψ e.2.2`.
   - `H2`: `(a e : ℝ) < 0` and `1 < (b e : ℝ)` for all `e ∈ T₁`, with target
     `Real.log (-(a e : ℝ)) = ψ e.1 - ψ e.2.2`.
-/

-- Credit: @scott-cmd11

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1

open Finset EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma line_eq_of_mem_of_ne {p q a b : ℝ²} (hab : a ≠ b)
    (ha : a ∈ line[ℝ, p, q]) (hb : b ∈ line[ℝ, p, q]) :
    line[ℝ, a, b] = line[ℝ, p, q] := by
  have hle1 : line[ℝ, a, b] ≤ line[ℝ, p, q] := by
    rw [affineSpan_le]
    intro x hx
    rcases hx with hx | hx
    · rw [hx]; exact ha
    · rw [Set.mem_singleton_iff.mp hx]; exact hb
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

private lemma twelve_mul_card_le {S : Finset ℝ²} {T₁ : Finset (S × S × S)}
    (hinj : (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hL4 : ∀ e ∈ T₁, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * T₁.card ≤ S.card * (S.card - 1) := by
  let P (e : S × S × S) : Finset (ℝ² × ℝ²) :=
    (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).offDiag
  have hP_card : ∀ e ∈ T₁, (P e).card = 12 := by
    intro e he
    have h4 : (S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])).card = 4 := by
      have hnc := (hL4 e he).2
      have hset : ((S.filter (fun p => p ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) : Finset ℝ²) : Set ℝ²) =
          (line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] : Set ℝ²) ∩ (S : Set ℝ²) := by
        ext p; simp [and_comm]
      rw [← Set.ncard_coe_finset, hset]
      exact hnc
    dsimp [P]
    rw [offDiag_card, h4]
  have hsub : T₁.biUnion P ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨e, _, hpe⟩ := mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hpe
    exact mem_offDiag.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hq).1, hne⟩
  have hdisj : (T₁ : Set (S × S × S)).PairwiseDisjoint P := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro pq hpq₁ hpq₂
    obtain ⟨hp1, hq1, hpqne⟩ := mem_offDiag.mp hpq₁
    obtain ⟨hp2, hq2, _⟩ := mem_offDiag.mp hpq₂
    have hl1 := line_eq_of_mem_of_ne hpqne (mem_filter.mp hp1).2 (mem_filter.mp hq1).2
    have hl2 := line_eq_of_mem_of_ne hpqne (mem_filter.mp hp2).2 (mem_filter.mp hq2).2
    exact hne (hinj he₁ he₂ (hl1.symm.trans hl2))
  have hcard : (T₁.biUnion P).card ≤ S.offDiag.card := card_le_card hsub
  rw [card_biUnion hdisj, offDiag_card] at hcard
  have hsum : ∑ e ∈ T₁, (P e).card = 12 * T₁.card := by
    rw [sum_congr rfl hP_card, sum_const, smul_eq_mul, mul_comm]
  rw [hsum] at hcard
  have hmul : S.card * S.card - S.card = S.card * (S.card - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → 12 * μ < 1 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        12 * T₁.card ≤ S.card * (S.card - 1) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      μ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁, 0 < (a e : ℝ)) →
      (∀ e ∈ T₁, (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
      ∃ T ⊆ T₁, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ ψ : ℝ² → ℝ, ∀ e ∈ T, Real.log (a e : ℝ) = ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²)

def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → 12 * μ < 1 → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₁ : Finset (S × S × S)) (a b : (S × S × S) → ℝˣ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        12 * T₁.card ≤ S.card * (S.card - 1) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, (a e : ℝ) + (b e : ℝ) = 1 ∧
          (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (b e : ℝ) • (e.2.1 : ℝ²))) →
      μ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      (∀ e ∈ T₁, (a e : ℝ) < 0 ∧ 1 < (b e : ℝ)) →
      (∀ e ∈ T₁, (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
      ∃ T ⊆ T₁, ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        ∃ ψ : ℝ² → ℝ, ∀ e ∈ T, Real.log (-(a e : ℝ)) = ψ (e.1 : ℝ²) - ψ (e.2.2 : ℝ²)

theorem main :
    H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3.H2 := by
  intro h1 h2 μ hμ
  by_cases hμ12 : 1 ≤ 12 * μ
  · refine ⟨1, by norm_num, 1, fun S hS1 _ T₁ _ _ hstruct hdens _ _ => ?_⟩
    have h12 := twelve_mul_card_le hstruct.2.1 (fun e he => (hstruct.2.2.1 e he).2.2.2)
    have hlt : S.card * (S.card - 1) < S.card ^ 2 := by
      have h1 : S.card * (S.card - 1) + S.card = S.card ^ 2 := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← sq]
        exact Nat.sub_add_cancel (by nlinarith)
      omega
    have h12lt : 12 * T₁.card < S.card ^ 2 := lt_of_le_of_lt h12 hlt
    have h12r : (12 : ℝ) * (T₁.card : ℝ) < (S.card : ℝ) ^ 2 := by exact_mod_cast h12lt
    have hSpos : (0 : ℝ) < (S.card : ℝ) ^ 2 := by positivity
    nlinarith
  push Not at hμ12
  obtain ⟨ρ₁, hρ₁, N₁, hN₁⟩ := h1 μ hμ hμ12
  obtain ⟨ρ₂, hρ₂, N₂, hN₂⟩ := h2 μ hμ hμ12
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, max N₁ N₂, ?_⟩
  intro S hS hcap T₁ a b hstruct hdens hsign hdeg
  have h12 := twelve_mul_card_le hstruct.2.1 (fun e he => (hstruct.2.2.1 e he).2.2.2)
  rcases hsign with hpos | hneg
  · obtain ⟨T, hTsub, hTcard, ψ, hψ⟩ :=
      hN₁ S (le_trans (le_max_left _ _) hS) hcap T₁ a b
        ⟨hstruct.1, hstruct.2.1, h12, hstruct.2.2.1, hstruct.2.2.2.1, hstruct.2.2.2.2⟩
        hdens hpos hdeg
    refine ⟨T, hTsub, le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)) hTcard,
      ψ, fun e he => ?_⟩
    rw [abs_of_pos (hpos e (hTsub he))]
    exact hψ e he
  · have hneg' : ∀ e ∈ T₁, (a e : ℝ) < 0 ∧ 1 < (b e : ℝ) := fun e he => by
      have ha := hneg e he
      have hab := (hstruct.2.2.2.2 e he).1
      exact ⟨ha, by linarith⟩
    obtain ⟨T, hTsub, hTcard, ψ, hψ⟩ :=
      hN₂ S (le_trans (le_max_right _ _) hS) hcap T₁ a b
        ⟨hstruct.1, hstruct.2.1, h12, hstruct.2.2.1, hstruct.2.2.2.1, hstruct.2.2.2.2⟩
        hdens hneg' hdeg
    refine ⟨T, hTsub, le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) hTcard,
      ψ, fun e he => ?_⟩
    rw [abs_of_neg (hneg e (hTsub he))]
    exact hψ e he

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R1
