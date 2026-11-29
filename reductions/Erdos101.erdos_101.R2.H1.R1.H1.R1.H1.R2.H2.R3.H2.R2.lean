import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3
import Mathlib

/-!
# Additive Four-Cycle Defect Collision Reduction on a Minimum-Degree Core

We reduce additive logarithmic coboundary extraction on a dense sign-uniform minimum-degree
bipartite core of 3-colored collinear triples to three decoupled components:

1. H1 establishes four-cycle supersaturation on any dense minimum-degree bipartite graph.
2. H2 extracts a dense additive coboundary subgraph whenever a dense four-cycle family has
   positive collision density for its additive four-cycle defects.
3. H3 isolates the geometric core directly in terms of Euclidean distance ratios and inner
   product signs, eliminating the barycentric unit coefficients altogether.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical

private lemma barycentric_sub {x y z : ℝ²} {a b : ℝ}
    (hab : a + b = 1) (hz : z = a • x + b • y) :
    z - y = a • (x - y) := by
  have hb : b = 1 - a := by linarith
  rw [hz, hb, sub_smul, one_smul, smul_sub]
  abel

private lemma barycentric_mem_line {x y z : ℝ²} {a b : ℝ}
    (hab : a + b = 1) (hz : z = a • x + b • y) :
    z ∈ line[ℝ, x, y] := by
  have hlm : AffineMap.lineMap y x a = z := by
    rw [AffineMap.lineMap_apply_module, hz]
    have hb : b = 1 - a := by linarith
    rw [hb]
    abel
  rw [← hlm, Set.pair_comm]
  exact AffineMap.lineMap_mem_affineSpan_pair a y x

private lemma log_abs_eq_log_dist_sub {x y z : ℝ²} {a b : ℝ}
    (ha : a ≠ 0) (hxy : x ≠ y) (hab : a + b = 1) (hz : z = a • x + b • y) :
    Real.log |a| = Real.log (dist z y) - Real.log (dist x y) := by
  have hdisp : z - y = a • (x - y) := barycentric_sub hab hz
  have hdist : dist z y = |a| * dist x y := by
    rw [dist_eq_norm, dist_eq_norm, hdisp, norm_smul, Real.norm_eq_abs]
  have hdxy : dist x y ≠ 0 := dist_ne_zero.mpr hxy
  have habs : |a| ≠ 0 := abs_ne_zero.mpr ha
  rw [hdist, Real.log_mul habs hdxy]
  ring

private lemma inner_barycentric {x y z : ℝ²} {a b : ℝ}
    (hab : a + b = 1) (hz : z = a • x + b • y) :
    inner ℝ (z - y) (x - y) = a * ‖x - y‖ ^ 2 := by
  rw [barycentric_sub hab hz, inner_smul_left, real_inner_self_eq_norm_sq]
  simp

/-- Ordered nondegenerate four-cycle supersaturation for dense minimum-degree bipartite
graphs. -/
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ (X : Type) [Fintype X],
    N ≤ Fintype.card X → ∀ E : Finset (X × X),
      μ * (Fintype.card X : ℝ) ^ 2 ≤ E.card →
      (∀ p ∈ E, (μ / 2) * (Fintype.card X : ℝ) ≤ ((E.filter (fun q => q.1 = p.1)).card : ℝ) ∧
        (μ / 2) * (Fintype.card X : ℝ) ≤ ((E.filter (fun q => q.2 = p.2)).card : ℝ)) →
      κ * (Fintype.card X : ℝ) ^ 4 ≤
        (((E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
          (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)).card : ℝ)

/-- Positive collision density of additive four-cycle defects on a quartically dense
four-cycle family yields a quadratically dense additive coboundary subgraph. -/
def H2 : Prop :=
  ∀ (κ η : ℝ), 0 < κ → 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ (X : Type) [Fintype X]
    (E : Finset (X × X)) (w : X × X → ℝ),
      let Q := (E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
        (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
      let δ := fun q : (X × X) × (X × X) =>
        w q.1 - w (q.1.1, q.2.2) + w q.2 - w (q.2.1, q.1.2)
      κ * (Fintype.card X : ℝ) ^ 4 ≤ Q.card →
      η * (Q.card : ℝ) ^ 2 ≤ (((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card : ℝ) →
      ∃ E' ⊆ E, ρ * (Fintype.card X : ℝ) ^ 2 ≤ E'.card ∧
        ∃ f g : X → ℝ, ∀ p ∈ E', w p = f p.1 - g p.2

/-- Positive collision density for additive logarithmic distance-ratio four-cycle defects
on a sign-uniform minimum-degree core of 3-colored collinear triples on distinct four-point
lines. -/
def H3 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ (T₁ : Finset (S × S × S)) (w : S × S → ℝ),
      (ExplicitDisjoint T₁ ∧
        (T₁ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²)) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T₁, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        (∀ e ∈ T₁, w (e.1, e.2.2) =
          Real.log (dist (e.2.2 : ℝ²) (e.2.1 : ℝ²)) -
          Real.log (dist (e.1 : ℝ²) (e.2.1 : ℝ²)))) →
      μ * (S.card : ℝ) ^ 2 ≤ T₁.card →
      ((∀ e ∈ T₁, 0 < inner ℝ ((e.2.2 : ℝ²) - (e.2.1 : ℝ²)) ((e.1 : ℝ²) - (e.2.1 : ℝ²))) ∨
        (∀ e ∈ T₁, inner ℝ ((e.2.2 : ℝ²) - (e.2.1 : ℝ²)) ((e.1 : ℝ²) - (e.2.1 : ℝ²)) < 0)) →
      (∀ e ∈ T₁, (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.1 = e.1)).card : ℝ) ∧
        (μ / 2) * (S.card : ℝ) ≤ ((T₁.filter (fun e' => e'.2.2 = e.2.2)).card : ℝ)) →
      let E := T₁.image (fun e => (e.1, e.2.2))
      let Q := (E ×ˢ E).filter (fun q => q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧
        (q.1.1, q.2.2) ∈ E ∧ (q.2.1, q.1.2) ∈ E)
      let δ := fun q : (S × S) × (S × S) =>
        w q.1 - w (q.1.1, q.2.2) + w q.2 - w (q.2.1, q.1.2)
      η * (Q.card : ℝ) ^ 2 ≤ (((Q ×ˢ Q).filter (fun r => δ r.1 = δ r.2)).card : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3.H2 := by
  intro hC4 hCob hColl μ hμ
  obtain ⟨κ, hκ, N₁, hN₁⟩ := hC4 μ hμ
  obtain ⟨η, hη, N₃, hN₃⟩ := hColl μ hμ
  obtain ⟨ρ, hρ, hCob'⟩ := hCob κ η hκ hη
  refine ⟨ρ, hρ, max N₁ N₃, ?_⟩
  intro S hS hcap T₁ a b hmark hcard hsign hdeg
  obtain ⟨hED, hInj, hPts, ⟨c, hc⟩, hBary⟩ := hmark
  have hprojInj : (T₁ : Set (S × S × S)).InjOn (fun e => (e.1, e.2.2)) := by
    intro e₁ he₁ e₂ he₂ heq
    obtain ⟨h1, h22⟩ := Prod.mk.inj heq
    rcases e₁ with ⟨x₁, y₁, z₁⟩
    rcases e₂ with ⟨x₂, y₂, z₂⟩
    dsimp only at h1 h22
    subst h1
    subst h22
    have hy : y₁ = y₂ := hED.inj₁ he₁ he₂
    subst hy
    rfl
  let w : S × S → ℝ := fun p =>
    if h : ∃ e ∈ T₁, e.1 = p.1 ∧ e.2.2 = p.2 then
      Real.log (dist (h.choose.2.2 : ℝ²) (h.choose.2.1 : ℝ²)) -
      Real.log (dist (h.choose.1 : ℝ²) (h.choose.2.1 : ℝ²))
    else 0
  have hw_eq : ∀ e ∈ T₁, w (e.1, e.2.2) =
      Real.log (dist (e.2.2 : ℝ²) (e.2.1 : ℝ²)) -
      Real.log (dist (e.1 : ℝ²) (e.2.1 : ℝ²)) := by
    intro e he
    have hex : ∃ e' ∈ T₁, e'.1 = e.1 ∧ e'.2.2 = e.2.2 := ⟨e, he, rfl, rfl⟩
    have hch : hex.choose = e := by
      have hspec := hex.choose_spec
      exact hprojInj hspec.1 he (Prod.ext hspec.2.1 hspec.2.2)
    simp only [w, dif_pos hex, hch]
  have hw_log : ∀ e ∈ T₁, Real.log |(a e : ℝ)| = w (e.1, e.2.2) := by
    intro e he
    rw [hw_eq e he]
    have hne : (e.1 : ℝ²) ≠ (e.2.1 : ℝ²) := Subtype.coe_ne_coe.mpr (hPts e he).1
    exact log_abs_eq_log_dist_sub (a e).ne_zero hne (hBary e he).1 (hBary e he).2
  have hPts' : ∀ e ∈ T₁, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
      line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro e he
    obtain ⟨h1, h2, h3, h4⟩ := hPts e he
    exact ⟨h1, h2, h3, barycentric_mem_line (hBary e he).1 (hBary e he).2, h4⟩
  have hsign' :
      (∀ e ∈ T₁, 0 < inner ℝ ((e.2.2 : ℝ²) - (e.2.1 : ℝ²)) ((e.1 : ℝ²) - (e.2.1 : ℝ²))) ∨
      (∀ e ∈ T₁, inner ℝ ((e.2.2 : ℝ²) - (e.2.1 : ℝ²)) ((e.1 : ℝ²) - (e.2.1 : ℝ²)) < 0) := by
    rcases hsign with hpos | hneg
    · left
      intro e he
      rw [inner_barycentric (hBary e he).1 (hBary e he).2]
      have hne : (e.1 : ℝ²) - (e.2.1 : ℝ²) ≠ 0 :=
        sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (hPts e he).1)
      exact mul_pos (hpos e he) (sq_pos_of_pos (norm_pos_iff.mpr hne))
    · right
      intro e he
      rw [inner_barycentric (hBary e he).1 (hBary e he).2]
      have hne : (e.1 : ℝ²) - (e.2.1 : ℝ²) ≠ 0 :=
        sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr (hPts e he).1)
      exact mul_neg_of_neg_of_pos (hneg e he) (sq_pos_of_pos (norm_pos_iff.mpr hne))
  let E : Finset (S × S) := T₁.image (fun e => (e.1, e.2.2))
  have hEcard : E.card = T₁.card := Finset.card_image_of_injOn hprojInj
  have hEcard_le : μ * (Fintype.card S : ℝ) ^ 2 ≤ E.card := by
    rw [Fintype.card_coe, hEcard]
    exact hcard
  have hEdeg : ∀ p ∈ E,
      (μ / 2) * (Fintype.card S : ℝ) ≤ ((E.filter (fun q => q.1 = p.1)).card : ℝ) ∧
      (μ / 2) * (Fintype.card S : ℝ) ≤ ((E.filter (fun q => q.2 = p.2)).card : ℝ) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    rw [Fintype.card_coe]
    have hL : (E.filter (fun q => q.1 = e.1)).card = (T₁.filter (fun e' => e'.1 = e.1)).card := by
      have hfe : E.filter (fun q => q.1 = e.1) =
          (T₁.filter (fun e' => e'.1 = e.1)).image (fun e' => (e'.1, e'.2.2)) := by
        simpa [E] using (Finset.filter_image (s := T₁) (f := fun e' : S × S × S => (e'.1, e'.2.2))
          (p := fun q : S × S => q.1 = e.1))
      rw [hfe]
      exact Finset.card_image_of_injOn (hprojInj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    have hR : (E.filter (fun q => q.2 = e.2.2)).card = (T₁.filter (fun e' => e'.2.2 = e.2.2)).card := by
      have hfe : E.filter (fun q => q.2 = e.2.2) =
          (T₁.filter (fun e' => e'.2.2 = e.2.2)).image (fun e' => (e'.1, e'.2.2)) := by
        simpa [E] using (Finset.filter_image (s := T₁) (f := fun e' : S × S × S => (e'.1, e'.2.2))
          (p := fun q : S × S => q.2 = e.2.2))
      rw [hfe]
      exact Finset.card_image_of_injOn (hprojInj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    rw [hL, hR]
    exact hdeg e he
  have hQcard := hN₁ S (by rw [Fintype.card_coe]; exact (le_max_left N₁ N₃).trans hS) E hEcard_le
    (by
      intro p hp
      convert hEdeg p hp)
  have hQcoll := hN₃ S ((le_max_right N₁ N₃).trans hS) hcap T₁ w
    ⟨hED, hInj, hPts', ⟨c, hc⟩, hw_eq⟩ hcard hsign' hdeg
  obtain ⟨E', hE'sub, hE'card, f, g, hfg⟩ := hCob' S E w hQcard (by convert hQcoll)
  let T : Finset (S × S × S) := T₁.filter (fun e => (e.1, e.2.2) ∈ E')
  have hTsub : T ⊆ T₁ := Finset.filter_subset _ _
  have hTimg : T.image (fun e => (e.1, e.2.2)) = E' := by
    ext p
    simp only [Finset.mem_image, T, Finset.mem_filter]
    constructor
    · rintro ⟨e, ⟨_, hp⟩, rfl⟩
      exact hp
    · intro hp
      rcases Finset.mem_image.mp (hE'sub hp) with ⟨e, he, rfl⟩
      exact ⟨e, ⟨he, hp⟩, rfl⟩
  have hTcard : T.card = E'.card := by
    rw [← hTimg]
    exact (Finset.card_image_of_injOn (hprojInj.mono (Finset.coe_subset.mpr hTsub))).symm
  refine ⟨T, hTsub, ?_, ?_⟩
  · rw [hTcard]
    simpa [Fintype.card_coe] using hE'card
  · refine ⟨fun x => if hx : x ∈ S then (if c x = 0 then f ⟨x, hx⟩ else g ⟨x, hx⟩) else 0, ?_⟩
    intro e he
    have he₁ : e ∈ T₁ := hTsub he
    have he' : (e.1, e.2.2) ∈ E' := (Finset.mem_filter.mp he).2
    have hc0 : c (e.1 : ℝ²) = 0 := (hc e he₁).1
    have hc2 : c (e.2.2 : ℝ²) ≠ 0 := by
      rw [(hc e he₁).2.2]
      decide
    rw [hw_log e he₁, hfg (e.1, e.2.2) he']
    simp only [e.1.2, e.2.2.2, ↓reduceDIte, hc0, hc2, ↓reduceIte, Subtype.coe_eta]

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R2_H2_R3_H2_R2
