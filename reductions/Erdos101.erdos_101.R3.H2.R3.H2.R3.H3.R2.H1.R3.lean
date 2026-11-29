import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2

/-!
# Heavy link-edge extraction, low-constant closure, and 8-anchor common apex set

We reduce the small-neighborhood heavy-pivot branch into three steps:
1. `H1`: In a 3-uniform link family `F` at pivot `v` supported inside a neighborhood `N`
   with `v ∉ N` and cardinality at most half of `n`, the quadratic link degree lower bound
   forces `25 ≤ c` and produces a heavy neighbor `w ∈ N` of linear co-degree.
2. `H2`: In any 3-uniform hypergraph `Δ ⊆ U.powersetCard 3`, the co-degree of distinct
   vertices `v` and `w` equals the number of third vertices `u ∈ U` forming `{v, w, u} ∈ Δ`.
3. `H3`: The narrowed open core with `25 ≤ c`, a heavy four-rich edge `line[ℝ, v, w]`
   avoiding `B` with disjoint anchor sets `(W v ∪ W w).card = 8`, and a linear-size
   common clean-triangle apex set.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3

open EuclideanGeometry Finset
open scoped BigOperators Classical

/-- Link-degree cap and averaging on `N` with at most half the points: closes `c ≤ 24` and
extracts a heavy neighbor `w ∈ N` of linear co-degree. -/
def H1 : Prop :=
  ∀ (N : Finset ℝ²) (F : Finset (Finset ℝ²)) (v : ℝ²) (c n : ℕ),
    0 < n → v ∉ N → 2 * N.card ≤ n →
    (∀ s ∈ F, s.card = 3 ∧ v ∈ s ∧ s.erase v ⊆ N) →
    3 * n ^ 2 ≤ c * F.card →
    25 ≤ c ∧ ∃ w ∈ N, 12 * n ≤ c * (F.filter (fun s => w ∈ s)).card

/-- Co-degree of distinct vertices `v` and `w` in a 3-uniform hypergraph equals the count
of common third vertices `u ∈ U` completing a hyperedge `{v, w, u} ∈ Δ`. -/
def H2 : Prop :=
  ∀ (U : Finset ℝ²) (Δ : Finset (Finset ℝ²)) (v w : ℝ²),
    Δ ⊆ U.powersetCard 3 → v ≠ w →
    (Δ.filter (fun s => v ∈ s ∧ w ∈ s)).card =
      (U.filter (fun u => u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset ℝ²) ∈ Δ)).card

/-- Narrowed open core: `25 ≤ c`, heavy pivot `v` with small four-rich neighborhood, and heavy
four-rich edge `line[ℝ, v, w]` avoiding `B` with 8 combined anchors and linear apex set. -/
def H3 : Prop :=
  ∀ c C : ℕ, 25 ≤ c →
    ∃ K N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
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
        ∀ v ∈ T \ B, 3 * T.card ^ 2 ≤ c * (Δ.filter (fun s => v ∈ s)).card →
        2 * ((T \ B).filter (fun p => p ≠ v ∧
          line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))).card ≤ T.card →
        ∀ w ∈ T \ B, w ≠ v →
        line[ℝ, v, w] ∈ linesWithPointsFor 4 (T : Set ℝ²) →
        (∀ a ∈ B, a ∉ line[ℝ, v, w]) →
        Disjoint (W v) (W w) →
        (W v ∪ W w).card = 8 →
        12 * T.card ≤ c * ((T \ B).filter (fun u =>
          u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset ℝ²) ∈ Δ)).card →
        c ^ 2 * ∑ u ∈ T \ B, (Δ.filter (fun s => u ∈ s)).card ^ 2 < 9 * T.card ^ 5

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2.H1 := by
  intro h1 h2 h3 c C hc6
  by_cases hc25 : 25 ≤ c
  · obtain ⟨K, N, hN⟩ := h3 c C hc25
    refine ⟨K, max 1 N, ?_⟩
    intro T B hNT hcol hBT hB2 hord W hW Δ v hvU hvdeg hnb
    have hTpos : 0 < T.card := by omega
    have hNT' : N ≤ T.card := le_trans (le_max_right 1 N) hNT
    let Nv := (T \ B).filter (fun p => p ≠ v ∧ line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    let F := Δ.filter (fun s => v ∈ s)
    have hv_not_Nv : v ∉ Nv := by
      intro hv
      exact (Finset.mem_filter.mp hv).2.1 rfl
    have hF_prop : ∀ s ∈ F, s.card = 3 ∧ v ∈ s ∧ s.erase v ⊆ Nv := by
      intro s hsF
      obtain ⟨hsΔ, hvs⟩ := Finset.mem_filter.mp hsF
      obtain ⟨hspow, _, hs_edges⟩ := Finset.mem_filter.mp hsΔ
      obtain ⟨hsU, hscard⟩ := Finset.mem_powersetCard.mp hspow
      refine ⟨hscard, hvs, ?_⟩
      intro p hp
      obtain ⟨hpv, hps⟩ := Finset.mem_erase.mp hp
      refine Finset.mem_filter.mpr ⟨hsU hps, hpv, ?_⟩
      exact (hs_edges v hvs p hps hpv.symm).1
    obtain ⟨_, w, hwNv, hwdeg⟩ := h1 Nv F v c T.card hTpos hv_not_Nv hnb hF_prop hvdeg
    obtain ⟨hwU, hwv, hvw4⟩ := Finset.mem_filter.mp hwNv
    have hF_eq : F.filter (fun s => w ∈ s) = Δ.filter (fun s => v ∈ s ∧ w ∈ s) := by
      ext s
      simp [F, and_assoc]
    rw [hF_eq] at hwdeg
    have hcodeg := h2 (T \ B) Δ v w (Finset.filter_subset _ _) hwv.symm
    rw [hcodeg] at hwdeg
    have hapex_pos :
        0 < ((T \ B).filter (fun u => u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset ℝ²) ∈ Δ)).card := by
      by_contra h0
      have hzero :
          ((T \ B).filter (fun u => u ≠ v ∧ u ≠ w ∧ ({v, w, u} : Finset ℝ²) ∈ Δ)).card = 0 := by
        omega
      rw [hzero, mul_zero] at hwdeg
      omega
    obtain ⟨u0, hu0⟩ := Finset.card_pos.mp hapex_pos
    obtain ⟨_, _, _, hs0Δ⟩ := Finset.mem_filter.mp hu0
    have hvw_edge := (Finset.mem_filter.mp hs0Δ).2.2 v (by simp) w (by simp) hwv.symm
    have hvw_avoidB : ∀ a ∈ B, a ∉ line[ℝ, v, w] := hvw_edge.2.1
    have hvw_disj : Disjoint (W v) (W w) :=
      hvw_edge.2.2 v hvU w hwU hwv.symm
        (left_mem_affineSpan_pair ℝ v w) (right_mem_affineSpan_pair ℝ v w)
    have hW_union_card : (W v ∪ W w).card = 8 := by
      rw [Finset.card_union_of_disjoint hvw_disj, (hW v hvU).1, (hW w hwU).1]
    exact hN T B hNT' hcol hBT hB2 hord W hW v hvU hvdeg hnb
      w hwU hwv hvw4 hvw_avoidB hvw_disj hW_union_card hwdeg
  · refine ⟨0, 1, ?_⟩
    intro T B hNT _ _ _ _ W _ Δ v _ hvdeg hnb
    have hTpos : 0 < T.card := by omega
    let Nv := (T \ B).filter (fun p => p ≠ v ∧ line[ℝ, v, p] ∈ linesWithPointsFor 4 (T : Set ℝ²))
    let F := Δ.filter (fun s => v ∈ s)
    have hv_not_Nv : v ∉ Nv := by
      intro hv
      exact (Finset.mem_filter.mp hv).2.1 rfl
    have hF_prop : ∀ s ∈ F, s.card = 3 ∧ v ∈ s ∧ s.erase v ⊆ Nv := by
      intro s hsF
      obtain ⟨hsΔ, hvs⟩ := Finset.mem_filter.mp hsF
      obtain ⟨hspow, _, hs_edges⟩ := Finset.mem_filter.mp hsΔ
      obtain ⟨hsU, hscard⟩ := Finset.mem_powersetCard.mp hspow
      refine ⟨hscard, hvs, ?_⟩
      intro p hp
      obtain ⟨hpv, hps⟩ := Finset.mem_erase.mp hp
      refine Finset.mem_filter.mpr ⟨hsU hps, hpv, ?_⟩
      exact (hs_edges v hvs p hps hpv.symm).1
    obtain ⟨hc25', _⟩ := h1 Nv F v c T.card hTpos hv_not_Nv hnb hF_prop hvdeg
    exact absurd hc25' hc25

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3
