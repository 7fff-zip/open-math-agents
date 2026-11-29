import OMAReductions.R_Erdos101_erdos_101_R6_H2_R4
import Mathlib.Tactic

-- Reduction Erdos101.erdos_101.R6.H2.R4.H2.R1 of step Erdos101.erdos_101.R6.H2.R4.H2
-- Credit: @JustinFleenor

/-!
# Exact bucket-multiplicity stratification, two-sided dyadic shell regularization, and slope/abscissa fiber bounds

Reduces `OMA.R_Erdos101_erdos_101_R6_H2_R4.H2` (subquadratic sparsity of dyadic `D`-near-regular
dual four-fold concurrency arrangements) by proving three unconditional structural bounds on dual
line arrangements and splitting the remaining analysis into exact bucket-multiplicity pigeonholing,
two-sided degree regularization inside the pure `k`-hit concurrency shell, and sparsity of the
resulting `k`-uniform two-sided regular configuration.

Unconditionally proved below:
1. `dual_bucket_incidence_lower`: double-counting incidences between the dyadic bucket `B ⊆ A` and
   `Q` gives `B.card * D ≤ ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card`.
2. `dual_slope_parallel_cap`: for every dual line `a ∈ A`, the parallel class of slope `a 0` in `A`
   is disjoint from the `3 * deg_Q(a)` partner lines across concurrency vertices on `a`, yielding
   `(A.filter (fun b => b 0 = a 0)).card + 3 * deg_Q(a) ≤ A.card`.
3. `dual_vertical_abscissa_cap`: since non-vertical lines `y = a 0 * x - a 1` meet each vertical
   line `X = x` once, the 4-element line stars of vertices in `Q` with first coordinate `x` are
   pairwise disjoint in `A`, giving `4 * (Q.filter (fun q => q 0 = x)).card ≤ A.card`.
-/

namespace OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators

/-- Bucket-multiplicity shell pigeonholing: if `B ⊆ A` meets every `q ∈ Q` in at most `4` lines
and accumulates at least `|B| * D` incidences with `Q`, then for some exact multiplicity
`k ∈ {1, 2, 3, 4}` the pure `k`-hit concurrency shell `Qk ⊆ Q` satisfies
`|B| * D ≤ 4 * (k * |Qk|)`. -/
def H1 : Prop :=
  ∀ (A Q B : Finset ℝ²) (D : ℕ), B ⊆ A →
    (∀ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 4) →
    B.card * D ≤ ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card →
    ∃ (k : ℕ) (Qk : Finset ℝ²), 1 ≤ k ∧ k ≤ 4 ∧ Qk ⊆ Q ∧
      B.card * D ≤ 4 * (k * Qk.card) ∧
      ∀ q ∈ Qk, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = k

/-- Two-sided dyadic degree pruning inside a pure `k`-hit concurrency shell: iteratively removing
lines of `B` with `Qk`-degree at most `D / 32` along with their incident concurrency vertices
preserves exact `k`-uniformity on every surviving vertex while retaining at least half of `Qk` and
`1 / 16` of `B`. -/
def H2 : Prop :=
  ∀ (B Qk : Finset ℝ²) (D k : ℕ), 1 ≤ k ∧ k ≤ 4 → 0 < B.card → 0 < D →
    B.card * D ≤ 4 * (k * Qk.card) →
    (∀ q ∈ Qk, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = k) →
    (∀ b ∈ B, (Qk.filter (fun q => q 1 = b 0 * q 0 - b 1)).card < 2 * D) →
    ∃ B' Q' : Finset ℝ², B' ⊆ B ∧ Q' ⊆ Qk ∧
      Qk.card ≤ 2 * Q'.card ∧
      B.card ≤ 16 * B'.card ∧
      (∀ q ∈ Q', (B'.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = k) ∧
      (∀ b ∈ B', D < 32 * (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card ∧
        (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card < 2 * D)

/-- Subquadratic sparsity of pure `k`-uniform two-sided dyadically regularized dual four-fold
concurrency arrangements equipped with parallel-class and vertical-abscissa fiber bounds. -/
def H3 : Prop :=
  ∀ η c : ℝ, 0 < η → 0 < c → ∃ N : ℕ,
    ∀ (A Q B' Q' : Finset ℝ²) (D k : ℕ), N ≤ A.card →
      B' ⊆ A → Q' ⊆ Q → 1 ≤ k → k ≤ 4 →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      (∀ a ∈ A, η * (A.card : ℝ) ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
      (∀ a ∈ A, (A.filter (fun b => b 0 = a 0)).card +
        3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ A.card) →
      (∀ x : ℝ, 4 * (Q.filter (fun q => q 0 = x)).card ≤ A.card) →
      12 * Q.card ≤ A.card * (A.card - 1) →
      16 * (Q.card : ℝ) ^ 2 ≤ (A.card : ℝ) *
        ∑ a ∈ A, ((Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card : ℝ) ^ 2 →
      η * (A.card : ℝ) ≤ D → 3 * D ≤ A.card →
      (c / 16) * (A.card : ℝ) ≤ B'.card →
      (c / 32) * (A.card : ℝ) ^ 2 ≤ Q'.card →
      (∀ q ∈ Q', (B'.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = k) →
      (∀ b ∈ B', D < 32 * (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card ∧
        (Q'.filter (fun q => q 1 = b 0 * q 0 - b 1)).card < 2 * D) →
      (Q.card : ℝ) < η * (A.card : ℝ) ^ 2

theorem dual_bucket_incidence_lower {Q B : Finset ℝ²} {D : ℕ}
    (hBdeg : ∀ b ∈ B, D ≤ (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card ∧
      (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card < 2 * D) :
    B.card * D ≤ ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card := by
  have hswap : ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card =
      ∑ b ∈ B, (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card := by
    calc
      ∑ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card
        = ∑ q ∈ Q, ∑ b ∈ B, if q 1 = b 0 * q 0 - b 1 then 1 else 0 := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.card_filter]
      _ = ∑ b ∈ B, ∑ q ∈ Q, if q 1 = b 0 * q 0 - b 1 then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ B, (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.card_filter]
  rw [hswap]
  calc
    B.card * D = ∑ _b ∈ B, D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ b ∈ B, (Q.filter (fun q => q 1 = b 0 * q 0 - b 1)).card :=
        Finset.sum_le_sum fun b hb => (hBdeg b hb).1

theorem dual_slope_parallel_cap {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).card = 4)
    {a : ℝ²} (ha : a ∈ A) :
    (A.filter (fun b => b 0 = a 0)).card +
      3 * (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card ≤ A.card := by
  let Sa := A.filter (fun b => b 0 = a 0)
  let P := Q.filter (fun q => q 1 = a 0 * q 0 - a 1)
  let fiber : ℝ² → Finset ℝ² := fun q => (A.filter (fun b => q 1 = b 0 * q 0 - b 1)).erase a
  have hdisjP : (P : Set ℝ²).PairwiseDisjoint fiber := by
    intro q1 hq1 q2 hq2 hne
    apply Finset.disjoint_left.mpr
    intro b hb1 hb2
    obtain ⟨hba, hb1'⟩ := Finset.mem_erase.mp hb1
    have hb2' := (Finset.mem_erase.mp hb2).2
    exact hne (OMA.R_Erdos101_erdos_101_R6_H2_R4.dual_pair_unique_concurrency hba.symm
      (Finset.mem_filter.mp hq1).2 (Finset.mem_filter.mp hb1').2
      (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hb2').2)
  have hcard : ∀ q ∈ P, (fiber q).card = 3 := by
    intro q hq
    obtain ⟨hqQ, hqa⟩ := Finset.mem_filter.mp hq
    dsimp only [fiber]
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hqa⟩), hQ4 q hqQ]
  have hdisjSa : Disjoint Sa (P.biUnion fiber) := by
    apply Finset.disjoint_left.mpr
    intro b hbSa hbU
    have hb0 : b 0 = a 0 := (Finset.mem_filter.mp hbSa).2
    obtain ⟨q, hqP, hbf⟩ := Finset.mem_biUnion.mp hbU
    obtain ⟨hba, hbq⟩ := Finset.mem_erase.mp hbf
    have hqa : q 1 = a 0 * q 0 - a 1 := (Finset.mem_filter.mp hqP).2
    have hqb : q 1 = b 0 * q 0 - b 1 := (Finset.mem_filter.mp hbq).2
    have hb1 : b 1 = a 1 := by rw [hb0] at hqb; linarith
    apply hba
    ext i; fin_cases i
    · exact hb0
    · exact hb1
  have hsub : Sa ∪ P.biUnion fiber ⊆ A := by
    intro b hb
    rcases Finset.mem_union.mp hb with hbSa | hbU
    · exact (Finset.mem_filter.mp hbSa).1
    · obtain ⟨q, _, hbf⟩ := Finset.mem_biUnion.mp hbU
      exact (Finset.mem_filter.mp (Finset.mem_erase.mp hbf).2).1
  calc
    Sa.card + 3 * P.card = Sa.card + ∑ q ∈ P, (fiber q).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = Sa.card + (P.biUnion fiber).card := by rw [Finset.card_biUnion hdisjP]
    _ = (Sa ∪ P.biUnion fiber).card := (Finset.card_union_of_disjoint hdisjSa).symm
    _ ≤ A.card := Finset.card_le_card hsub

theorem dual_vertical_abscissa_cap {A Q : Finset ℝ²}
    (hQ4 : ∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) (x : ℝ) :
    4 * (Q.filter (fun q => q 0 = x)).card ≤ A.card := by
  let Qx := Q.filter (fun q => q 0 = x)
  let star : ℝ² → Finset ℝ² := fun q => A.filter (fun a => q 1 = a 0 * q 0 - a 1)
  have hdisj : (Qx : Set ℝ²).PairwiseDisjoint star := by
    intro q1 hq1 q2 hq2 hne
    apply Finset.disjoint_left.mpr
    intro a ha1 ha2
    have hx1 : q1 0 = x := (Finset.mem_filter.mp hq1).2
    have hx2 : q2 0 = x := (Finset.mem_filter.mp hq2).2
    have hy1 : q1 1 = a 0 * q1 0 - a 1 := (Finset.mem_filter.mp ha1).2
    have hy2 : q2 1 = a 0 * q2 0 - a 1 := (Finset.mem_filter.mp ha2).2
    apply hne
    ext i; fin_cases i
    · exact hx1.trans hx2.symm
    · rw [hx1] at hy1; rw [hx2] at hy2; exact hy1.trans hy2.symm
  have hcard : ∀ q ∈ Qx, (star q).card = 4 := fun q hq => hQ4 q (Finset.mem_filter.mp hq).1
  have hsub : Qx.biUnion star ⊆ A := by
    intro a ha
    obtain ⟨q, _, haq⟩ := Finset.mem_biUnion.mp ha
    exact (Finset.mem_filter.mp haq).1
  calc
    4 * Qx.card = ∑ q ∈ Qx, (star q).card := by
      rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Qx.biUnion star).card := (Finset.card_biUnion hdisj).symm
    _ ≤ A.card := Finset.card_le_card hsub

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R6_H2_R4.H2 := by
  intro h1 h2 h3 η c hη hc
  obtain ⟨N3, hsparse⟩ := h3 η c hη hc
  refine ⟨max N3 1, fun A Q B D hAN hBA hA5 hQ4 hAdeg hpack hcs hBcard hDge hDle hBD hBdeg => ?_⟩
  have hA1 : 1 ≤ A.card := (le_max_right _ _).trans hAN
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA1
  have hBpos : 0 < B.card := by
    have : (0 : ℝ) < (B.card : ℝ) := lt_of_lt_of_le (mul_pos hc hApos) hBcard
    exact_mod_cast this
  have hDpos : 0 < D := by
    have : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le (mul_pos hη hApos) hDge
    exact_mod_cast this
  have hB4 : ∀ q ∈ Q, (B.filter (fun b => q 1 = b 0 * q 0 - b 1)).card ≤ 4 := by
    intro q hq
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hBA)).trans (hA5 q)
  have hinc := dual_bucket_incidence_lower hBdeg
  obtain ⟨k, Qk, hk1, hk4, hQkQ, hBDk, hQkk⟩ := h1 A Q B D hBA hB4 hinc
  have hBdegQk : ∀ b ∈ B, (Qk.filter (fun q => q 1 = b 0 * q 0 - b 1)).card < 2 * D := by
    intro b hb
    exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ hQkQ)) (hBdeg b hb).2
  obtain ⟨B', Q', hB'B, hQ'Qk, hQ'card, hB'card, hQ'k, hB'deg⟩ :=
    h2 B Qk D k ⟨hk1, hk4⟩ hBpos hDpos hBDk hQkk hBdegQk
  have hB'real : (c / 16) * (A.card : ℝ) ≤ (B'.card : ℝ) := by
    have h16 : (B.card : ℝ) ≤ 16 * (B'.card : ℝ) := by exact_mod_cast hB'card
    linarith
  have hQ'real : (c / 32) * (A.card : ℝ) ^ 2 ≤ (Q'.card : ℝ) := by
    have hkQk : k * Qk.card ≤ 4 * Qk.card := Nat.mul_le_mul_right _ hk4
    have h32nat : B.card * D ≤ 32 * Q'.card := by omega
    have h32 : (B.card : ℝ) * (D : ℝ) ≤ 32 * (Q'.card : ℝ) := by exact_mod_cast h32nat
    linarith
  exact hsparse A Q B' Q' D k ((le_max_left _ _).trans hAN) (hB'B.trans hBA) (hQ'Qk.trans hQkQ)
    hk1 hk4 hA5 hQ4 hAdeg (fun a ha => dual_slope_parallel_cap hQ4 ha)
    (dual_vertical_abscissa_cap hQ4) hpack hcs hDge hDle hB'real hQ'real hQ'k hB'deg

end OMA.R_Erdos101_erdos_101_R6_H2_R4_H2_R1
