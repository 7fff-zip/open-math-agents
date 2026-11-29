import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5
import Mathlib

-- Reduction Erdos101.erdos_101.R5.H2.R5.H2.R3 of step Erdos101.erdos_101.R5.H2.R5.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/3 & 1 Density Closure and Complete-4-Line Minimum-Degree Core Peeling for Dyadic Three-Webs

Reduces `Erdos101.erdos_101.R5.H2.R5.H2` (linear-size impossibility for focal-triangle three-webs
equipped with exact `[1, 3]`-fiber packing caps, transversal grid caps, and a dyadic
`D`-near-regular web sub-bucket `W' ⊆ W`) by proving unconditionally:

1. **Sharp universal `1 / 3` closure on `η`**: `η * |V| ≤ D` combined with `3 * D ≤ |V|`
   unconditionally closes every `1 / 3 < η` with `N = 1`.
2. **Sharp universal `1` closure on `c`**: `c * |V| ≤ |W'| ≤ |W| ≤ 3 * |P1| ≤ |V| - 1`
   unconditionally closes every `1 ≤ c` with `N = 1`.
3. **Ordered-pair four-line packing (`four_line_pair_packing`)**: any finite family `L` of
   four-point lines of `V` satisfies `12 * L.card ≤ V.card * (V.card - 1)`.

For `0 < η ≤ 1 / 3` and `0 < c < 1`, this splits the remaining regime cleanly into:
- `H1`: bipartite incidence double-counting on `(W', L0)` (`4 * |L0| ≥ c * η * |V|^2`) followed by
  iterative complete-4-line minimum-degree core peeling (`|L'| ≥ (c * η / 8) * |V|^2`,
  `(3 * c * η / 2) * |V|^2 ≤ |V'|^2`, and `deg_{L'}(p) ≥ (c * η / 8) * |V|` for all `p ∈ V'`);
- `H2`: sparsity of focal-triangle three-webs carrying a strictly minimum-degree complete-4-line
  core `(V', L')`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Bipartite incidence double-counting on a dyadic sub-bucket `W' ⊆ V` and iterative complete-4-line
minimum-degree core peeling (`0 < η ≤ 1 / 3`, `0 < c < 1`). -/
def H1 : Prop :=
  ∀ η c : ℝ, 0 < η → η ≤ 1 / 3 → 0 < c → c < 1 →
    ∀ (V W' : Finset ℝ²) (D : ℕ), W' ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      c * (V.card : ℝ) ≤ (W'.card : ℝ) →
      η * (V.card : ℝ) ≤ (D : ℝ) →
      (∀ p ∈ W',
        D ≤ ((OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset.filter (fun L => p ∈ L)).card) →
      ∃ (V' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        V' ⊆ V ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (V' : Set ℝ²)) ∧
        (c * η / 8) * (V.card : ℝ) ^ 2 ≤ (L'.card : ℝ) ∧
        (3 * c * η / 2) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 ∧
        (∀ p ∈ V', (c * η / 8) * (V.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ))

/-- Sparsity of focal-triangle three-webs equipped with `[1, 3]`-fiber packing caps, transversal
grid caps, and a strictly minimum-degree complete-4-line core `(V', L')`. -/
def H2 : Prop :=
  ∀ η c : ℝ, 0 < η → η ≤ 1 / 3 → 0 < c → c < 1 → ∃ N : ℕ,
    ∀ (V W W' V' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ V.card → W ⊆ V → W' ⊆ W → V' ⊆ V →
      NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q1 q2 q3 : ℝ², q1 ∈ V → q2 ∈ V → q3 ∈ V →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        Disjoint (W.image (fun p => line[ℝ, q1, p])) (W.image (fun p => line[ℝ, q2, p])) →
        Disjoint (W.image (fun p => line[ℝ, q2, p])) (W.image (fun p => line[ℝ, q3, p])) →
        Disjoint (W.image (fun p => line[ℝ, q3, p])) (W.image (fun p => line[ℝ, q1, p])) →
        W.card ≤ 3 * (W.image (fun p => line[ℝ, q1, p])).card →
        W.card ≤ 3 * (W.image (fun p => line[ℝ, q2, p])).card →
        W.card ≤ 3 * (W.image (fun p => line[ℝ, q3, p])).card →
        3 * (W.image (fun p => line[ℝ, q1, p])).card ≤ V.card - 1 →
        3 * (W.image (fun p => line[ℝ, q2, p])).card ≤ V.card - 1 →
        3 * (W.image (fun p => line[ℝ, q3, p])).card ≤ V.card - 1 →
        W.card ≤ (W.image (fun p => line[ℝ, q1, p])).card *
          (W.image (fun p => line[ℝ, q2, p])).card →
        c * (V.card : ℝ) ≤ W'.card →
        η * (V.card : ℝ) ≤ D →
        3 * D ≤ V.card →
        (3 * c * η / 2) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 →
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (V' : Set ℝ²)) →
        (∀ p ∈ V', (c * η / 8) * (V.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) →
        (L'.card : ℝ) < (c * η / 8) * (V.card : ℝ) ^ 2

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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R5.H2 := by
  intro h1 h2 η c hη hc
  by_cases hbig_eta : 1 / 3 < η
  · refine ⟨1, fun V W W' D hN _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hDlo hDhi _ => ?_⟩
    have hDhiR : (3 : ℝ) * (D : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hDhi
    have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith
  · have hη3 : η ≤ 1 / 3 := not_lt.mp hbig_eta
    by_cases hbig_c : 1 ≤ c
    · refine ⟨1, fun V W W' D hN _ hW'W _ _ _ _ _ _ _ _ _ _ _ _ hW1 _ _ hP1 _ _ _ hW'card _ _ _ => ?_⟩
      have hle : W'.card ≤ V.card - 1 := (Finset.card_le_card hW'W).trans (hW1.trans hP1)
      have hltN : W'.card < V.card := by omega
      have hltR : (W'.card : ℝ) < (V.card : ℝ) := by exact_mod_cast hltN
      have hVpos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
    · have hc1 : c < 1 := not_le.mp hbig_c
      obtain ⟨N2, hN2⟩ := h2 η c hη hη3 hc hc1
      refine ⟨N2, fun V W W' D hN hWV hW'W h5 q1 q2 q3 hq1 hq2 hq3 hqnc hWprop
          hd12 hd23 hd31 hW1 hW2 hW3 hP1 hP2 hP3 hgrid hW'card hDlo hDhi hdeg => ?_⟩
      obtain ⟨V', L', hV'V, hL'4, hL'card, hV'sq, hV'deg⟩ :=
        h1 η c hη hη3 hc hc1 V W' D (hW'W.trans hWV) h5 hW'card hDlo (fun p hp => (hdeg p hp).1)
      have hlt := hN2 V W W' V' L' D hN hWV hW'W hV'V h5 q1 q2 q3 hq1 hq2 hq3 hqnc hWprop
        hd12 hd23 hd31 hW1 hW2 hW3 hP1 hP2 hP3 hgrid hW'card hDlo hDhi hV'sq hL'4 hV'deg
      linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R3
