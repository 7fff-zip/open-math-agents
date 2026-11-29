import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4
import Mathlib

-- Reduction Erdos101.erdos_101.R5.H2.R4.H2.R3 of step Erdos101.erdos_101.R5.H2.R4.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/3 Star-Packing Closure, Logarithmic Ceva Zero-Sum Lifting, and Complete-4-Line Core Peeling

Reduces `Erdos101.erdos_101.R5.H2.R4.H2` (signed barycentric Ceva-ratio three-web sparsity in a
single barycentric chamber `(s1, s2, s3)` around a non-collinear focal triangle `(q1, q2, q3)`) by
proving unconditionally:

1. **Sharp universal `1 / 3` star-packing closure (`star_four_lines_card_le`)**: for any `p ∈ V`,
   distinct four-point lines through `p` partition triples inside `V.erase p`, forcing
   `3 * A.card + 1 ≤ V.card`. This unconditionally closes every density `1 / 3 ≤ c` with `N = 1`.
2. **Exact logarithmic Ceva zero-sum identity (`log_ceva_zero_sum`)**: in any single signed
   barycentric chamber `0 < s1 * b1 ∧ 0 < s2 * b2 ∧ 0 < s3 * b3` (`s1, s2, s3 ∈ {-1, 1}`), the
   signed Ceva ratios satisfy the exact additive zero-sum identity
   `Real.log ((s2 * s3) * (b2 / b3)) + Real.log ((s3 * s1) * (b3 / b1)) + Real.log ((s1 * s2) * (b1 / b2)) = 0`.
3. **Ordered-pair four-line packing (`four_line_pair_packing`)**: any finite family `L` of
   four-point lines of `V` satisfies `12 * L.card ≤ V.card * (V.card - 1)`.

For `0 < c < 1 / 3`, this splits the remaining sub-`1/3` regime into:
- `H1`: star-to-hypergraph incidence double-counting (`4 * |L0| ≥ c^2 * |V|^2`) and iterative
  complete-4-line minimum-degree core peeling (`|L'| ≥ (c^2 / 8) * |V|^2`,
  `(3 * c^2 / 2) * |V|^2 ≤ |V'|^2`, and `deg_{L'}(p) ≥ (c^2 / 8) * |V|` for all `p ∈ V'`);
- `H2`: sparsity of single-chamber logarithmic-Ceva-zero-sum barycentric three-webs equipped with
  a strictly minimum-degree complete-4-line core `(V', L')`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Star-to-hypergraph collection and complete-4-line minimum-degree core peeling: from `W' ⊆ V`
(`c * |V| ≤ |W'|`, `0 < c < 1 / 3`) where every `p ∈ W'` lies on at least `c * |V|` four-point
lines of `V`, extract `V' ⊆ V` and a finite family `L'` of four-point lines of `V'` with
`(c ^ 2 / 8) * |V| ^ 2 ≤ |L'|`, `(3 * c ^ 2 / 2) * |V| ^ 2 ≤ |V'| ^ 2`, and
`∀ p ∈ V', (c ^ 2 / 8) * |V| ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 3 →
    ∀ V W' : Finset ℝ², W' ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      (∀ p ∈ W', ∃ A : Finset (AffineSubspace ℝ ℝ²), c * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      c * (V.card : ℝ) ≤ (W'.card : ℝ) →
      ∃ (V' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        V' ⊆ V ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
        (c ^ 2 / 8) * (V.card : ℝ) ^ 2 ≤ (L'.card : ℝ) ∧
        (3 * c ^ 2 / 2) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 ∧
        (∀ p ∈ V', (c ^ 2 / 8) * (V.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ))

/-- Sparsity of single-chamber logarithmic-Ceva-zero-sum barycentric three-webs with 3-point fiber
caps and a strictly minimum-degree complete-4-line core `(V', L')` for `0 < c < 1 / 3`. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 3 → ∃ N : ℕ,
    ∀ (V W' V' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ V.card → W' ⊆ V → V' ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q1 q2 q3 : ℝ², q1 ∈ V → q2 ∈ V → q3 ∈ V →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        ∀ s1 s2 s3 : ℝ, (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) → (s3 = 1 ∨ s3 = -1) →
          ¬ (s1 = -1 ∧ s2 = -1 ∧ s3 = -1) →
          c * (V.card : ℝ) ≤ (W'.card : ℝ) →
          (∀ p ∈ W', ∃ b1 b2 b3 : ℝ,
            b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧
            0 < s1 * b1 ∧ 0 < s2 * b2 ∧ 0 < s3 * b3 ∧
            Real.log ((s2 * s3) * (b2 / b3)) + Real.log ((s3 * s1) * (b3 / b1)) +
              Real.log ((s1 * s2) * (b1 / b2)) = 0) →
          (∀ r : ℝ, (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
            b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b3 ≠ 0 ∧ b2 / b3 = r)).card ≤ 3) →
          (∀ r : ℝ, (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
            b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b1 ≠ 0 ∧ b3 / b1 = r)).card ≤ 3) →
          (∀ r : ℝ, (W'.filter (fun p => ∃ b1 b2 b3 : ℝ,
            b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧ b2 ≠ 0 ∧ b1 / b2 = r)).card ≤ 3) →
          (3 * c ^ 2 / 2) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 →
          (∀ l ∈ L', l ∈ linesWithPointsFor 4 (V' : Set ℝ²)) →
          (∀ p ∈ V', (c ^ 2 / 8) * (V.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) →
          (L'.card : ℝ) < (c ^ 2 / 8) * (V.card : ℝ) ^ 2

/-- Sharp star-packing cap: `3 * |A| + 1 ≤ |V|` for any star of four-point lines through `p ∈ V`. -/
theorem star_four_lines_card_le {V : Finset ℝ²} {p : ℝ²} (hp : p ∈ V)
    {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    3 * A.card + 1 ≤ V.card := by
  let P : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (V.filter (fun q => q ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q h1 h2 => ?_
    obtain ⟨hqp, hq1⟩ := Finset.mem_erase.mp h1
    obtain ⟨_, hq2⟩ := Finset.mem_erase.mp h2
    have e1 := OMA.R_Erdos101_erdos_101_R5.line_through (hA L1 hL1).2
      (hA L1 hL1).1 (Finset.mem_filter.mp hq1).2 hqp.symm
    have e2 := OMA.R_Erdos101_erdos_101_R5.line_through (hA L2 hL2).2
      (hA L2 hL2).1 (Finset.mem_filter.mp hq2).2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hsub : A.biUnion P ⊆ V.erase p := by
    intro q hq
    obtain ⟨L, _, hqP⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqF⟩ := Finset.mem_erase.mp hqP
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqF).1⟩
  have hcardP : ∀ L ∈ A, (P L).card = 3 := by
    intro L hL
    have h4 := OMA.R_Erdos101_erdos_101_R5.four_points (hA L hL).2
    have hpF : p ∈ V.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, (hA L hL).1⟩
    have hdrop := Finset.card_erase_add_one hpF
    dsimp only [P]
    omega
  have hle : 3 * A.card ≤ (V.erase p).card := by
    calc
      3 * A.card = ∑ _L ∈ A, 3 := by simp [mul_comm]
      _ = ∑ L ∈ A, (P L).card := Finset.sum_congr rfl fun L hL => (hcardP L hL).symm
      _ = (A.biUnion P).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (V.erase p).card := Finset.card_le_card hsub
  have hp_card := Finset.card_erase_add_one hp
  omega

/-- Ordered-pair packing for four-point lines: `12 * |L| ≤ |V| * (|V| - 1)`. -/
theorem four_line_pair_packing {V : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    12 * L.card ≤ V.card * (V.card - 1) := by
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun l => (V.filter (fun q => q ∈ l)).offDiag
  have hdisj : (L : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro l1 hl1 l2 hl2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := OMA.R_Erdos101_erdos_101_R5.line_through (hL l1 hl1)
      (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hq1).2 hpq
    have e2 := OMA.R_Erdos101_erdos_101_R5.line_through (hL l2 hl2)
      (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp hq2).2 hpq
    exact hne (e1.symm.trans e2)
  have hsub : L.biUnion P ⊆ V.offDiag := by
    intro pq hpq
    obtain ⟨l, _, hmem⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hmem
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hcardP : ∀ l ∈ L, (P l).card = 12 := by
    intro l hl
    have h4 := OMA.R_Erdos101_erdos_101_R5.four_points (hL l hl)
    simp only [P, Finset.offDiag_card, h4]
  have hoff : V.offDiag.card = V.card * (V.card - 1) := by
    rw [Finset.offDiag_card]
    cases hV : V.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  calc
    12 * L.card = ∑ _l ∈ L, 12 := by simp [mul_comm]
    _ = ∑ l ∈ L, (P l).card := Finset.sum_congr rfl fun l hl => (hcardP l hl).symm
    _ = (L.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ V.offDiag.card := Finset.card_le_card hsub
    _ = V.card * (V.card - 1) := hoff

lemma signed_ratio_eq_div {si sj bi bj : ℝ} (hsj : sj = 1 ∨ sj = -1) (hbj : bj ≠ 0) :
    (si * sj) * (bi / bj) = (si * bi) / (sj * bj) := by
  rcases hsj with rfl | rfl <;> (field_simp [hbj]; try ring)

/-- Exact logarithmic Ceva zero-sum identity on any signed barycentric chamber. -/
theorem log_ceva_zero_sum {s1 s2 s3 b1 b2 b3 : ℝ}
    (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (hb1 : 0 < s1 * b1) (hb2 : 0 < s2 * b2) (hb3 : 0 < s3 * b3) :
    Real.log ((s2 * s3) * (b2 / b3)) + Real.log ((s3 * s1) * (b3 / b1)) +
      Real.log ((s1 * s2) * (b1 / b2)) = 0 := by
  have hb1_ne : b1 ≠ 0 := fun h => by rw [h, mul_zero] at hb1; exact lt_irrefl 0 hb1
  have hb2_ne : b2 ≠ 0 := fun h => by rw [h, mul_zero] at hb2; exact lt_irrefl 0 hb2
  have hb3_ne : b3 ≠ 0 := fun h => by rw [h, mul_zero] at hb3; exact lt_irrefl 0 hb3
  rw [signed_ratio_eq_div hs3 hb3_ne, signed_ratio_eq_div hs1 hb1_ne, signed_ratio_eq_div hs2 hb2_ne]
  have hp1 : 0 < (s2 * b2) / (s3 * b3) := div_pos hb2 hb3
  have hp2 : 0 < (s3 * b3) / (s1 * b1) := div_pos hb3 hb1
  have hp3 : 0 < (s1 * b1) / (s2 * b2) := div_pos hb1 hb2
  rw [← Real.log_mul (ne_of_gt hp1) (ne_of_gt hp2),
    ← Real.log_mul (ne_of_gt (mul_pos hp1 hp2)) (ne_of_gt hp3)]
  have hprod : (s2 * b2) / (s3 * b3) * ((s3 * b3) / (s1 * b1)) * ((s1 * b1) / (s2 * b2)) = 1 := by
    have hs1_ne : s1 ≠ 0 := by rcases hs1 with rfl | rfl <;> norm_num
    have hs2_ne : s2 ≠ 0 := by rcases hs2 with rfl | rfl <;> norm_num
    have hs3_ne : s3 ≠ 0 := by rcases hs3 with rfl | rfl <;> norm_num
    field_simp [hb1_ne, hb2_ne, hb3_ne, hs1_ne, hs2_ne, hs3_ne]
  rw [hprod, Real.log_one]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R4.H2 := by
  intro h1 h2 c hc
  by_cases hbig : 1 / 3 ≤ c
  · refine ⟨1, fun V W' hN hW'V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstars => ?_⟩
    by_cases hW0 : W' = ∅
    · rw [hW0]
      simp only [Finset.card_empty, Nat.cast_zero]
      have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_pos hc hVpos
    · obtain ⟨p, hpW'⟩ := Finset.nonempty_iff_ne_empty.mpr hW0
      obtain ⟨A, hAcard, hA⟩ := hstars p hpW'
      have hcap := star_four_lines_card_le (hW'V hpW') hA
      have hcapR : (3 : ℝ) * (A.card : ℝ) + 1 ≤ (V.card : ℝ) := by exact_mod_cast hcap
      have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
  · have hlt3 : c < 1 / 3 := not_le.mp hbig
    obtain ⟨N2, hN2⟩ := h2 c hc hlt3
    refine ⟨N2, fun V W' hN hW'V h5 q1 q2 q3 hq1 hq2 hq3 hqnc
        s1 s2 s3 hs1 hs2 hs3 hnotneg hbary hf1 hf2 hf3 hstars => ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨V', L', hV'V, hL'4, hL'card, hV'sq, hdeg⟩ := h1 c hc hlt3 V W' hW'V h5 hstars hge
    have hlog : ∀ p ∈ W', ∃ b1 b2 b3 : ℝ,
        b1 + b2 + b3 = 1 ∧ b1 • q1 + b2 • q2 + b3 • q3 = p ∧
        0 < s1 * b1 ∧ 0 < s2 * b2 ∧ 0 < s3 * b3 ∧
        Real.log ((s2 * s3) * (b2 / b3)) + Real.log ((s3 * s1) * (b3 / b1)) +
          Real.log ((s1 * s2) * (b1 / b2)) = 0 := by
      intro p hp
      obtain ⟨b1, b2, b3, hsum, hrec, h1', h2', h3', _⟩ := hbary p hp
      exact ⟨b1, b2, b3, hsum, hrec, h1', h2', h3', log_ceva_zero_sum hs1 hs2 hs3 h1' h2' h3'⟩
    have hlt := hN2 V W' V' L' hN hW'V hV'V h5 q1 q2 q3 hq1 hq2 hq3 hqnc
      s1 s2 s3 hs1 hs2 hs3 hnotneg hge hlog hf1 hf2 hf3 hV'sq hL'4 hdeg
    linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R3
