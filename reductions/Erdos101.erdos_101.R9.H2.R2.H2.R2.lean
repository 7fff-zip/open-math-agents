import OMAReductions.R_Erdos101_erdos_101_R9_H2_R2
import Mathlib

-- Reduction Erdos101.erdos_101.R9.H2.R2.H2.R2 of step Erdos101.erdos_101.R9.H2.R2.H2
-- Credit: @joffewilliam

/-!
# Sharp 1/12 & 1/3 Density Closure and Complete-4-Vector Central-Plane Core Peeling

Reduces `Erdos101.erdos_101.R9.H2.R2.H2` (extremal sparsity for 3D four-vector central-plane
systems `(V, W, B, D)` with pair-packing conservation, Cauchy-Schwarz hinge energy, and dyadic
bucket `B ⊆ V`) by proving unconditionally:

1. **Sharp universal `1 / 12` closure on `ε`**: from `12 * |W| ≤ |V| * (|V| - 1) ≤ |V|^2`,
   every density `1 / 12 ≤ ε` is closed unconditionally with `N = 1`.
2. **Sharp universal `1 / 3` closure on `c` (`bucket_density_cap`)**: summing vertex degrees over
   `B ⊆ V` gives `c * |V|^2 ≤ |B| * D ≤ ∑_{v ∈ B} deg_W(v) ≤ ∑_{v ∈ V} deg_W(v) = 4 * |W|`, which
   combined with `12 * |W| ≤ |V| * (|V| - 1)` yields `3 * c * |V|^2 ≤ |V| * (|V| - 1) < |V|^2`,
   unconditionally closing every `1 / 3 ≤ c` with `N = 1`.

For `0 < ε < 1 / 12` and `0 < c < 1 / 3`, this splits the remaining regime into:
- `H1`: iterative complete-4-vector central-plane minimum-degree core peeling (`ε ↦ ε / 2`),
  extracting `(V', W')` (`V' ⊆ V`, `W' ⊆ W`) where every `w ∈ W'` retains all 4 of its orthogonal
  vectors inside `V'`, `(ε / 2) * |V|^2 ≤ |W'|`, `(6 * ε) * |V|^2 ≤ |V'|^2`, and every `v ∈ V'`
  lies on at least `(ε / 2) * |V|` central planes of `W'`;
- `H2`: sparsity of strictly minimum-degree complete-4-vector 3D central-plane cores `(V', W')`
  equipped with `12 * |W'| ≤ |V'| * (|V'| - 1)` and Cauchy-Schwarz hinge energy
  `16 * |W'|^2 ≤ |V'| * ∑_{v ∈ V'} deg_{W'}(v)^2`.
-/

namespace OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R2

open Finset
open scoped BigOperators Classical

/-- Iterative complete-4-vector 3D central-plane minimum-degree core peeling: from a pairwise
linearly independent vector set `V ⊆ ℝ³ \ {0}` and pairwise independent four-vector central-plane
normals `W` with `ε * |V|^2 < |W|` (`0 < ε < 1 / 12`), extract `V' ⊆ V` and `W' ⊆ W` such that
every `w ∈ W'` has all 4 of its orthogonal vectors inside `V'`, `(ε / 2) * |V|^2 ≤ |W'|`,
`(6 * ε) * |V|^2 ≤ |V'|^2`, and every `v ∈ V'` lies on at least `(ε / 2) * |V|` central planes of
`W'`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 →
    ∀ V W : Finset (Fin 3 → ℝ),
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
      (∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
      ε * (V.card : ℝ) ^ 2 < (W.card : ℝ) →
      ∃ V' W' : Finset (Fin 3 → ℝ),
        V' ⊆ V ∧ W' ⊆ W ∧
        (∀ w ∈ W', (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) ∧
        (ε / 2) * (V.card : ℝ) ^ 2 ≤ (W'.card : ℝ) ∧
        (6 * ε) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 ∧
        (∀ v ∈ V', (ε / 2) * (V.card : ℝ) ≤
          ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ))

/-- Sparsity for strictly minimum-degree complete-4-vector 3D central-plane cores `(V', W')`
for densities `0 < ε < 1 / 12` and `0 < c < 1 / 3`. -/
def H2 : Prop :=
  ∀ ε c : ℝ, 0 < ε → ε < 1 / 12 → 0 < c → c < 1 / 3 → ∃ N : ℕ,
    ∀ V V' W' : Finset (Fin 3 → ℝ),
      N ≤ V.card → V' ⊆ V →
      (∀ v ∈ V', v ≠ 0) →
      (∀ u ∈ V', ∀ v ∈ V', u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4) →
      (∀ w ∈ W', w ≠ 0 ∧
        (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4) →
      (∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2) →
      12 * W'.card ≤ V'.card * (V'.card - 1) →
      16 * W'.card ^ 2 ≤ V'.card *
        ∑ v ∈ V', (W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ^ 2 →
      (6 * ε) * (V.card : ℝ) ^ 2 ≤ (V'.card : ℝ) ^ 2 →
      (∀ v ∈ V', (ε / 2) * (V.card : ℝ) ≤
        ((W'.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card : ℝ)) →
      (W'.card : ℝ) < (ε / 2) * (V.card : ℝ) ^ 2

/-- Bucket incidence lower bound: `|B| * D ≤ 4 * |W|`. -/
theorem bucket_mul_le_four_card {V W B : Finset (Fin 3 → ℝ)} {D : ℕ}
    (hBV : B ⊆ V)
    (hW4 : ∀ w ∈ W, w ≠ 0 ∧
      (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4)
    (hBdeg : ∀ v ∈ B, D ≤ (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card) :
    B.card * D ≤ 4 * W.card := by
  calc
    B.card * D = ∑ _v ∈ B, D := by simp
    _ ≤ ∑ v ∈ B, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card :=
      Finset.sum_le_sum hBdeg
    _ ≤ ∑ v ∈ V, (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card :=
      Finset.sum_le_sum_of_subset hBV
    _ = 4 * W.card := OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_sum_deg hW4

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R9_H2_R2.H2 := by
  intro h1 h2 ε c hε hc
  by_cases hbig_e : 1 / 12 ≤ ε
  · refine ⟨1, fun V W B D _ _ _ _ _ _ hpack _ _ _ _ _ _ _ => ?_⟩
    have h12 : 12 * W.card ≤ V.card ^ 2 := by
      have hle : V.card * (V.card - 1) ≤ V.card * V.card :=
        Nat.mul_le_mul_left V.card (Nat.sub_le V.card 1)
      rw [sq]
      exact hpack.trans hle
    have h12R : (12 : ℝ) * (W.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast h12
    have hV2 : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  · have hlt12 : ε < 1 / 12 := not_le.mp hbig_e
    by_cases hbig_c : 1 / 3 ≤ c
    · refine ⟨1, fun V W B D hN _ _ _ hW4 _ hpack _ hBV _ _ _ hBD hBdeg => ?_⟩
      have h4 := bucket_mul_le_four_card hBV hW4 (fun v hv => (hBdeg v hv).1)
      have h3c : 3 * (B.card * D) ≤ V.card * (V.card - 1) := by omega
      have hltN : V.card * (V.card - 1) < V.card * V.card := by
        cases hV : V.card with
        | zero => omega
        | succ k =>
          have : (k + 1) * k < (k + 1) * (k + 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          simpa using this
      have h3lt : 3 * (B.card * D) < V.card ^ 2 := by
        have hsq : V.card ^ 2 = V.card * V.card := sq V.card
        omega
      have h3R : (3 : ℝ) * ((B.card : ℝ) * (D : ℝ)) < (V.card : ℝ) ^ 2 := by exact_mod_cast h3lt
      have hV2 : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    · have hlt3 : c < 1 / 3 := not_le.mp hbig_c
      obtain ⟨N2, hN2⟩ := h2 ε c hε hlt12 hc hlt3
      refine ⟨N2, fun V W B D hN hVne0 hVindep hle4 hW4 hWindep _ _ _ _ _ _ _ _ => ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨V', W', hV'sub, hW'sub, hW'4, hW'card, hV'sq, hdeg⟩ :=
        h1 ε hε hlt12 V W hVne0 hVindep hW4 hWindep hgt
      have hV'ne0 : ∀ v ∈ V', v ≠ 0 := fun v hv => hVne0 v (hV'sub hv)
      have hV'indep : ∀ u ∈ V', ∀ v ∈ V', u ≠ v → ∀ t : ℝ, u ≠ t • v :=
        fun u hu v hv => hVindep u (hV'sub hu) v (hV'sub hv)
      have hV'le4 : ∀ w : Fin 3 → ℝ, w ≠ 0 →
          (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ 4 :=
        fun w hw => (Finset.card_le_card (Finset.filter_subset_filter _ hV'sub)).trans (hle4 w hw)
      have hW'full : ∀ w ∈ W', w ≠ 0 ∧
          (V'.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = 4 :=
        fun w hw => ⟨(hW4 w (hW'sub hw)).1, hW'4 w hw⟩
      have hW'indep : ∀ w1 ∈ W', ∀ w2 ∈ W', w1 ≠ w2 → ∀ t : ℝ, w1 ≠ t • w2 :=
        fun w1 h1' w2 h2' => hWindep w1 (hW'sub h1') w2 (hW'sub h2')
      have hpack' :=
        OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_pair_packing hV'ne0 hV'indep hW'full hW'indep
      have hhinge' := OMA.R_Erdos101_erdos_101_R9_H2_R2.central_plane_hinge_energy hW'full
      have hlt := hN2 V V' W' hN hV'sub hV'ne0 hV'indep hV'le4 hW'full hW'indep
        hpack' hhinge' hV'sq hdeg
      linarith

end OMA.R_Erdos101_erdos_101_R9_H2_R2_H2_R2
