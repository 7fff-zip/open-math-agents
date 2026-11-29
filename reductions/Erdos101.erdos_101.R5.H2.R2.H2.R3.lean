import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R5.H2.R2.H2.R3 of step Erdos101.erdos_101.R5.H2.R2.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/12 Pair-Packing Closure and Complete-4-Line Minimum-Degree Core Peeling on Algebraic Curves

Reduces `Erdos101.erdos_101.R5.H2.R2.H2` (higher-degree algebraic curve four-point-line sparsity
on zero loci `F(x, y) = 0` of degree `4 ≤ deg F ≤ d`) by proving unconditionally:

1. **Sharp universal `1 / 12` pair-packing closure (`four_line_pair_packing`)**: each four-point
   line of `S` accounts for `12` ordered distinct pairs in `S.offDiag`, and distinct lines have
   disjoint ordered-pair sets (`OMA.R_Erdos101_erdos_101_R5.line_through`), giving
   `12 * |L_4(S)| ≤ |S| * (|S| - 1)`. This unconditionally closes every density `1 / 12 ≤ c` with
   `N = 1`.
2. **Algebraic-locus inheritance**: restricting to any subset `S' ⊆ S` preserves both
   `NonCollinearFor 5` and vanishing of `F` on every point of `S'`.

For `0 < c < 1 / 12`, this splits the remaining sub-`1/12` regime into:
- `H1`: iterative complete-4-line minimum-degree core peeling (`c ↦ c / 2`), extracting `S' ⊆ S`
  and `L' ⊆ L_4(S)` with every `l ∈ L'` a four-point line of `S'`, `(c / 2) * |S|^2 ≤ |L'|`,
  `(6 * c) * |S|^2 ≤ |S'|^2`, and `deg_{L'}(p) ≥ (c / 2) * |S|` for every `p ∈ S'`;
- `H2`: sparsity of strictly minimum-degree complete-4-line cores `(S', L')` supported on planar
  algebraic curves `F(x, y) = 0` of degree `4 ≤ deg F ≤ d` for `0 < c < 1 / 12`.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Iterative complete-4-line minimum-degree core peeling: from a `NonCollinearFor 5` planar set
`S` with `c * |S|^2 ≤ |L_4(S)|` (`0 < c < 1 / 12`), extract `S' ⊆ S` and a finite family `L'` of
four-point lines of `S'` such that `(c / 2) * |S|^2 ≤ |L'|`, `(6 * c) * |S|^2 ≤ |S'|^2`, and
every `p ∈ S'` lies on at least `(c / 2) * |S|` lines of `L'`. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / 12 →
    ∀ S : Finset ℝ², NonCollinearFor 5 (S : Set ℝ²) →
      c * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) →
      ∃ (S' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
        S' ⊆ S ∧
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (S' : Set ℝ²)) ∧
        (c / 2) * (S.card : ℝ) ^ 2 ≤ (L'.card : ℝ) ∧
        (6 * c) * (S.card : ℝ) ^ 2 ≤ (S'.card : ℝ) ^ 2 ∧
        (∀ p ∈ S', (c / 2) * (S.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ))

/-- Sparsity of strictly minimum-degree complete-4-line cores `(S', L')` on planar algebraic
curves of degree `4 ≤ deg F ≤ d` for densities `0 < c < 1 / 12`. -/
def H2 : Prop :=
  ∀ d : ℕ, ∀ c : ℝ, 0 < c → c < 1 / 12 → ∃ N : ℕ,
    ∀ (S S' : Finset ℝ²) (L' : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ S.card → S' ⊆ S → NonCollinearFor 5 (S' : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 4 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S', MvPolynomial.eval (fun i => p i) F = 0) →
        (6 * c) * (S.card : ℝ) ^ 2 ≤ (S'.card : ℝ) ^ 2 →
        (∀ l ∈ L', l ∈ linesWithPointsFor 4 (S' : Set ℝ²)) →
        (∀ p ∈ S', (c / 2) * (S.card : ℝ) ≤ ((L'.filter (fun l => p ∈ l)).card : ℝ)) →
        (L'.card : ℝ) < (c / 2) * (S.card : ℝ) ^ 2

/-- Ordered-pair packing for four-point lines: `12 * |L| ≤ |S| * (|S| - 1)`. -/
theorem four_line_pair_packing {S : Finset ℝ²} {L : Finset (AffineSubspace ℝ ℝ²)}
    (hL : ∀ l ∈ L, l ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * L.card ≤ S.card * (S.card - 1) := by
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun l => (S.filter (fun q => q ∈ l)).offDiag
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
  have hsub : L.biUnion P ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨l, _, hmem⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hmem
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hcardP : ∀ l ∈ L, (P l).card = 12 := by
    intro l hl
    have h4 := OMA.R_Erdos101_erdos_101_R5.four_points (hL l hl)
    simp only [P, Finset.offDiag_card, h4]
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card]
    cases hS : S.card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ, Nat.add_sub_cancel]
      simpa using this
  calc
    12 * L.card = ∑ _l ∈ L, 12 := by simp [mul_comm]
    _ = ∑ l ∈ L, (P l).card := Finset.sum_congr rfl fun l hl => (hcardP l hl).symm
    _ = (L.biUnion P).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * (S.card - 1) := hoff

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R2.H2 := by
  intro h1 h2 d c hc
  by_cases hbig : 1 / 12 ≤ c
  · refine ⟨1, fun S hN _ _ _ _ _ _ => ?_⟩
    have hfin := OMA.R_Erdos101_erdos_101_R5.four_lines_finite S
    set L0 : Finset (AffineSubspace ℝ ℝ²) := hfin.toFinset
    have hL0_mem : ∀ l ∈ L0, l ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun l hl =>
      (Set.Finite.mem_toFinset hfin).mp hl
    have hncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = L0.card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext l
      exact (Set.Finite.mem_toFinset hfin).symm
    have h12 := four_line_pair_packing hL0_mem
    have hltN : S.card * (S.card - 1) < S.card * S.card := by
      cases hS : S.card with
      | zero => omega
      | succ k =>
        exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h12_lt : 12 * L0.card < S.card ^ 2 := by
      have hsq : S.card ^ 2 = S.card * S.card := sq S.card
      omega
    have h12R : (12 : ℝ) * (L0.card : ℝ) < (S.card : ℝ) ^ 2 := by exact_mod_cast h12_lt
    have hS2_nn : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
    rw [hncard]
    nlinarith
  · have hlt12 : c < 1 / 12 := not_le.mp hbig
    obtain ⟨N2, hN2⟩ := h2 d c hc hlt12
    refine ⟨N2, fun S hN h5 F hFne hd4 hdd hFvan => ?_⟩
    by_contra hge
    push Not at hge
    obtain ⟨S', L', hS'sub, hL'4, hL'card, hS'sq, hdeg⟩ := h1 c hc hlt12 S h5 hge
    have h5' : NonCollinearFor 5 (S' : Set ℝ²) :=
      fun A hA => h5 A (hA.trans (Finset.coe_subset.mpr hS'sub))
    have hFvan' : ∀ p ∈ S', MvPolynomial.eval (fun i => p i) F = 0 :=
      fun p hp => hFvan p (hS'sub hp)
    have hlt := hN2 S S' L' hN hS'sub h5' F hFne hd4 hdd hFvan' hS'sq hL'4 hdeg
    linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R2_H2_R3
