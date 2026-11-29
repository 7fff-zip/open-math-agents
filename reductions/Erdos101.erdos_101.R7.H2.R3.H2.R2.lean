import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3

/-!
A dense family of four-point lines defines a graph on its points by joining
each pair on one of the lines. A copy of K₄ with no three vertices on a
single block supplies two centers and a secant through two intersections of
their pencils. This reduces the geometric estimate to counting those secants
for one fixed pair of centers.
-/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2

open EuclideanGeometry
open scoped Classical Finset

/- In the graph joining two vertices of the same block, the blocks supply
edge-disjoint copies of K₄. The graph removal lemma then gives a positive
density of labelled K₄s. Those with three vertices on one block contribute
only O(n³), since a pair determines its block. Average over the first two
vertices. The opposite pairs use at most six unordered pairs per block. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ ∃ K : ℕ,
    ∀ (V E : Type) (W : Finset V) (A : Finset E) (I : V → E → Prop),
      K ≤ W.card →
      (∀ L ∈ A, (W.filter (fun z => I z L)).card = 4) →
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ L ∈ A, ∀ M ∈ A,
        I x L → I y L → I x M → I y M → L = M) →
      c * (W.card : ℝ) ^ 2 ≤ A.card →
      ∃ p ∈ W, ∃ q ∈ W, p ≠ q ∧ ∃ L₀ ∈ A, I p L₀ ∧ I q L₀ ∧
        ∃ (G : Finset V) (T : Finset E), G ⊆ W ∧ T ⊆ A ∧
          (∀ z ∈ G, ¬ I z L₀ ∧ (∃ L ∈ A, I p L ∧ I z L) ∧
            ∃ M ∈ A, I q M ∧ I z M) ∧
          (∀ L ∈ T, ¬ I p L ∧ ¬ I q L ∧ 2 ≤ (G.filter (fun z => I z L)).card) ∧
          δ * (W.card : ℝ) ^ 2 ≤ T.card

/- The two centers p and q determine pencils of four-point lines. G consists
of intersections off their joining line. Count only secants meeting G twice
and avoiding both centers. -/
def H2 : Prop :=
  ∀ η c δ : ℝ, 0 < η → 0 < c → 0 < δ → ∃ N : ℕ,
    ∀ (U W B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (D : ℕ),
      N ≤ U.card → W ⊆ U → B ⊆ W → NonCollinearFor 5 (U : Set ℝ²) →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k, η * (U.card : ℝ) ≤ (C k).card ∧ ∀ b ∈ C k,
          3 ≤ (U.filter (fun z => z 1 = m k * z 0 + b)).card) →
        c * (U.card : ℝ) ≤ W.card → c * (W.card : ℝ) ≤ B.card →
        c * (W.card : ℝ) ≤ D → 3 * D ≤ W.card →
        (∀ L ∈ A, L ∈ linesWithPointsFor 4 (W : Set ℝ²) ∧ ∀ k b,
          (U.filter (fun z => z ∈ L ∧ z 1 = m k * z 0 + b)).card ≤ 1) →
        (∀ z ∈ W, c * (W.card : ℝ) ≤ (A.filter (fun L => z ∈ L)).card) →
        (∀ z ∈ B, D ≤ (A.filter (fun L => z ∈ L)).card ∧
          (A.filter (fun L => z ∈ L)).card < 2 * D) →
        ∀ p ∈ W, ∀ q ∈ W, p ≠ q → line[ℝ, p, q] ∈ A →
        ∀ (G : Finset ℝ²) (T : Finset (AffineSubspace ℝ ℝ²)), G ⊆ W → T ⊆ A →
          (∀ z ∈ G, z ∉ line[ℝ, p, q] ∧ line[ℝ, p, z] ∈ A ∧ line[ℝ, q, z] ∈ A) →
          (∀ L ∈ T, p ∉ L ∧ q ∉ L ∧ 2 ≤ (G.filter (fun z => z ∈ L)).card) →
          (T.card : ℝ) < δ * (W.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7_H2_R3.H2 := by
  intro extract sparse η c hη hc
  obtain ⟨δ, hδ, K, hex⟩ := extract c hc
  obtain ⟨N, hs⟩ := sparse η c δ hη hc hδ
  obtain ⟨J, hJ⟩ := exists_nat_ge ((K : ℝ) / c)
  refine ⟨max N J, ?_⟩
  intro U W B A D hN hWU hBW h5 m C hm hC hW hB hD hD' hA hdeg hbucket
  have hJU : J ≤ U.card := (le_max_right _ _).trans hN
  have hKW : K ≤ W.card := by
    have hK : (K : ℝ) ≤ (J : ℝ) * c := (div_le_iff₀ hc).mp hJ
    have hJU' : (J : ℝ) ≤ U.card := by exact_mod_cast hJU
    exact_mod_cast (calc (K : ℝ) ≤ (J : ℝ) * c := hK
      _ ≤ (U.card : ℝ) * c := mul_le_mul_of_nonneg_right hJU' hc.le
      _ ≤ (W.card : ℝ) := by rwa [mul_comm])
  have join := @OMA.R_Erdos101_erdos_101_R7.line_through W
  by_contra! hdense
  obtain ⟨p, hp, q, hq, hpq, L₀, hL₀, hp₀, hq₀, G, T, hGW, hTA, hG, hT, hlarge⟩ :=
    hex ℝ² (AffineSubspace ℝ ℝ²) W A (fun z L => z ∈ L) hKW
      (fun L hL => OMA.R_Erdos101_erdos_101_R7.four_points (hA L hL).1)
      (fun x _ y _ hxy L hL M hM hxL hyL hxM hyM =>
        (join (hA L hL).1 hxL hyL hxy).symm.trans (join (hA M hM).1 hxM hyM hxy))
      hdense
  have hbase := join (hA L₀ hL₀).1 hp₀ hq₀ hpq
  apply hlarge.not_gt
  apply hs U W B A D ((le_max_left _ _).trans hN) hWU hBW h5 m C hm
    (fun k => ⟨(hC k).1, fun b hb => ((hC k).2.2 b hb).1⟩)
    hW hB hD hD' hA hdeg hbucket p hp q hq hpq (hbase ▸ hL₀) G T hGW hTA _ hT
  intro z hz
  obtain ⟨hz₀, ⟨M, hM, hpM, hzM⟩, P, hP, hqP, hzP⟩ := hG z hz
  have hpz : p ≠ z := fun e => hz₀ (e ▸ hp₀)
  have hqz : q ≠ z := fun e => hz₀ (e ▸ hq₀)
  exact ⟨hbase ▸ hz₀, (join (hA M hM).1 hpM hzM hpz) ▸ hM,
    (join (hA P hP).1 hqP hzP hqz) ▸ hP⟩

end OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2
