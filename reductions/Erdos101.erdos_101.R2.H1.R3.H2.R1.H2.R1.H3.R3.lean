import OMAReductions.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1
import Mathlib

/-!
# Planar Menelaus, Collinear Rigidity & Coordinate Elimination (`R2.H1.R3.H2.R1.H2.R1.H3.R3`)

Previously we needed bounded triangle-ratio extraction `a x z * d x y / b y z ∈ K` (`K : Finset ℝˣ`)
across all supported triangles on an uncolored, un-regularized barycentric triple system `T₂` at
arbitrary positive density `0 < η₀`, carrying three existential unit tables `a, b, d : S → S → ℝˣ`.

This file proves unconditionally in Lean:
1. Off-diagonal Turán pair-packing ceiling `12 * T₂.card ≤ S.card * (S.card - 1) < S.card ^ 2` via
   line-injectivity onto `linesWithPointsFor 4 S`, unconditionally discharging all `η₀ ≥ 1 / 12`.
2. Exact 1D barycentric coordinate formulas `(a x z : ℝ) = (q₀ - z₀) / (q₀ - x₀)`,
   `(b y z : ℝ) = (z₀ - r₀) / (y₀ - r₀)`, and `(d x y : ℝ) = (p₀ - x₀) / (y₀ - p₀)` on non-vertical
   triples, completely eliminating the existential unit tables `a, b, d : S → S → ℝˣ`.
3. Collinear-triangle rigidity (`collinear_triangle_ratio_one`): on a 3-colored line-injective
   subsystem, any supported collinear triple `{x, y, z}` forces `line[ℝ, x, y] = line[ℝ, x, q]`,
   hence `(x, y, p) = (x, q, z)` and `a x z * d x y / b y z = 1`.
4. Exact planar Menelaus theorem (`menelaus_ratio_neg_one`): for any non-collinear triangle
   `{x, y, z}` with collinear witness points `{p, q, r}`, vanishing of `det(q - p, r - p)` factors
   as `(b y z * a x p + a x z * b y p) * det(y - x, z - x) = 0`, forcing
   `a x z * d x y / b y z = -1`.

It now suffices to prove:
- `H1`: 3-partite rainbow coloring and simultaneous `(η₁ / 54)` three-slot minimum-degree core
  extraction on `S × S × S`.
- `H2`: Boundedness of explicit first-coordinate cross-ratios strictly on doubly non-collinear
  configurations (`¬ Collinear ℝ {x, y, z}` and `¬ Collinear ℝ {p, q, r}`) in a 3-colored,
  minimum-degree regularized core at `0 < μ < 1 / 648`.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R3

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical BigOperators

/-- Three-partite rainbow coloring and simultaneous three-coordinate minimum-degree core extraction
for pairwise-distinct triples in `S × S × S`. -/
def H1 : Prop :=
  ∀ η₁ : ℝ, 0 < η₁ → ∀ (S : Finset ℝ²) (F : Finset (S × S × S)),
    η₁ * (S.card : ℝ) ^ 2 ≤ (F.card : ℝ) →
    (∀ e ∈ F, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2) →
    ∃ U ⊆ F, (η₁ / 54) * (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) ∧
      (∃ c : S → Fin 3, ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
      (∀ e ∈ U,
        (η₁ / 54) * (S.card : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
        (η₁ / 54) * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
        (η₁ / 54) * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ))

/-- Pure first-coordinate cross-ratio boundedness restricted strictly to doubly non-collinear
six-point configurations on a 3-colored, minimum-degree regularized core at `0 < μ < 1 / 648`. -/
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → μ < 1 / 648 → ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
  ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
  ∀ U : Finset (S × S × S), ExplicitDisjoint U → μ * (S.card : ℝ) ^ 2 ≤ (U.card : ℝ) →
  (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
  (∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
    line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
    (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
    (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
    (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1) →
  (∃ c : S → Fin 3, ∀ e ∈ U, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
  (∀ e ∈ U,
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.1 = e.1)).card : ℝ) ∧
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.1 = e.2.1)).card : ℝ) ∧
    μ * (S.card : ℝ) ≤ ((U.filter (fun f => f.2.2 = e.2.2)).card : ℝ)) →
  ∃ T : Finset (S × S × S), T ⊆ U ∧ η * (S.card : ℝ) ^ 2 ≤ (T.card : ℝ) ∧
    ∃ K : Finset ℝ, K.card ≤ k ∧ ∀ x y z p q r : S,
      (x, y, p) ∈ T → (x, q, z) ∈ T → (r, y, z) ∈ T →
      ¬ Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²) →
      ¬ Collinear ℝ ({(p : ℝ²), (q : ℝ²), (r : ℝ²)} : Set ℝ²) →
      (((q : ℝ²) 0 - (z : ℝ²) 0) / ((q : ℝ²) 0 - (x : ℝ²) 0)) *
        (((p : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (p : ℝ²) 0)) /
        (((z : ℝ²) 0 - (r : ℝ²) 0) / ((y : ℝ²) 0 - (r : ℝ²) 0)) ∈ K

/- ### Section 1. Line geometry, pair-packing bound, and collinear determinant equivalence -/

lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma four_points_card {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma four_line_pair_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => (S.filter (fun p => p ∈ L)).offDiag
  have hpairs_card (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) : (pairs L).card = 12 := by
    dsimp only [pairs]
    rw [Finset.offDiag_card, four_points_card (hA L hL)]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L₁ hL₁ L₂ hL₂ hne
    apply Finset.disjoint_left.mpr
    intro u hu1 hu2
    obtain ⟨hp1, hq1, hpq⟩ := Finset.mem_offDiag.mp hu1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp hu2
    have e1 := line_through_four (hA L₁ hL₁) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq
    have e2 := line_through_four (hA L₂ hL₂) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq
    exact hne (e1.symm.trans e2)
  have hsub : A.biUnion pairs ⊆ S.offDiag := by
    intro u hu
    obtain ⟨L, _, huL⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp huL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hpq⟩
  calc
    12 * A.card = ∑ L ∈ A, (pairs L).card := by
      rw [Finset.sum_congr rfl hpairs_card, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * (S.card - 1) := by
      rw [Finset.offDiag_card]
      cases S.card with
      | zero => simp
      | succ n => simp [Nat.mul_succ]

lemma mem_line_of_barycentric {x y z : ℝ²} {a b : ℝ}
    (hab : a + b = 1) (hxyz : a • x + b • y = z) :
    z ∈ line[ℝ, x, y] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨b, ?_⟩
  rw [AffineMap.lineMap_apply_module']
  have ha : a = 1 - b := by linarith
  apply r2_ext
  · have h0 := congrArg (fun p : ℝ² => p 0) hxyz
    change a * x 0 + b * y 0 = z 0 at h0
    change b * (y 0 - x 0) + x 0 = z 0
    rw [ha] at h0; linarith
  · have h1 := congrArg (fun p : ℝ² => p 1) hxyz
    change a * x 1 + b * y 1 = z 1 at h1
    change b * (y 1 - x 1) + x 1 = z 1
    rw [ha] at h1; linarith

lemma det_zero_of_collinear_triple {p q r : ℝ²}
    (hcol : Collinear ℝ ({p, q, r} : Set ℝ²)) :
    (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) = 0 := by
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v, hv⟩ := hcol
  obtain ⟨tp, htp⟩ := hv p (by simp)
  obtain ⟨tq, htq⟩ := hv q (by simp)
  obtain ⟨tr, htr⟩ := hv r (by simp)
  have hp0 : p 0 = tp * v 0 + p₀ 0 := congrArg (fun u : ℝ² => u 0) htp
  have hp1 : p 1 = tp * v 1 + p₀ 1 := congrArg (fun u : ℝ² => u 1) htp
  have hq0 : q 0 = tq * v 0 + p₀ 0 := congrArg (fun u : ℝ² => u 0) htq
  have hq1 : q 1 = tq * v 1 + p₀ 1 := congrArg (fun u : ℝ² => u 1) htq
  have hr0 : r 0 = tr * v 0 + p₀ 0 := congrArg (fun u : ℝ² => u 0) htr
  have hr1 : r 1 = tr * v 1 + p₀ 1 := congrArg (fun u : ℝ² => u 1) htr
  rw [hp0, hp1, hq0, hq1, hr0, hr1]
  ring

lemma mem_line_of_det_zero_nonvert {x y z : ℝ²} (hxy0 : x 0 ≠ y 0)
    (hdet : (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) = 0) :
    z ∈ line[ℝ, x, y] := by
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  refine ⟨(z 0 - x 0) / (y 0 - x 0), ?_⟩
  rw [AffineMap.lineMap_apply_module']
  apply r2_ext
  · change (z 0 - x 0) / (y 0 - x 0) * (y 0 - x 0) + x 0 = z 0
    field_simp [hdx]
    ring
  · change (z 0 - x 0) / (y 0 - x 0) * (y 1 - x 1) + x 1 = z 1
    field_simp [hdx]
    linarith

lemma collinear_line_pair (x y : ℝ²) : Collinear ℝ (line[ℝ, x, y] : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, x -ᵥ y, fun p hpL => ?_⟩
  have hv' : p -ᵥ x ∈ Submodule.span ℝ ({x -ᵥ y} : Set ℝ²) := by
    simpa only [vectorSpan_pair] using
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hpL (left_mem_affineSpan_pair ℝ x y)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hv'
  exact ⟨r, by rw [hr, vsub_vadd]⟩

lemma det_ne_zero_of_not_collinear {x y z : ℝ²} (hxy0 : x 0 ≠ y 0)
    (hncol : ¬ Collinear ℝ ({x, y, z} : Set ℝ²)) :
    (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0) ≠ 0 := by
  intro hdet
  have hzL : z ∈ line[ℝ, x, y] := mem_line_of_det_zero_nonvert hxy0 hdet
  apply hncol
  refine (collinear_line_pair x y).subset ?_
  intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact left_mem_affineSpan_pair ℝ _ _
  · exact right_mem_affineSpan_pair ℝ _ _
  · exact hzL

/- ### Section 2. 1D barycentric coordinate elimination, collinear rigidity, and Menelaus -/

lemma barycentric_formulas {x y p : ℝ²} {ax byp : ℝ}
    (hxy0 : x 0 ≠ y 0) (hsum : ax + byp = 1) (hpt : ax • x + byp • y = p) :
    ax = (y 0 - p 0) / (y 0 - x 0) ∧ byp = (p 0 - x 0) / (y 0 - x 0) := by
  have hdx : y 0 - x 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
  have h0 : ax * x 0 + byp * y 0 = p 0 := congrArg (fun u : ℝ² => u 0) hpt
  constructor
  · apply (eq_div_iff hdx).mpr
    have hb : byp = 1 - ax := by linarith
    rw [hb] at h0
    linarith
  · apply (eq_div_iff hdx).mpr
    have ha : ax = 1 - byp := by linarith
    rw [ha] at h0
    linarith

lemma collinear_triangle_ratio_one {S : Finset ℝ²} {T₂ : Finset (S × S × S)}
    (hinj : (T₂ : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    {a b d : S → S → ℝˣ}
    (habd : ∀ e ∈ T₂, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2)
    {x y z p q : S}
    (hxyp : (x, y, p) ∈ T₂) (hxqz : (x, q, z) ∈ T₂)
    (hxy0 : (x : ℝ²) 0 ≠ (y : ℝ²) 0) (hxz_ne : (x : ℝ²) ≠ (z : ℝ²))
    (hcol : Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²)) :
    a x z * d x y / b y z = 1 := by
  have hdet : ((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) -
      ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0) = 0 :=
    det_zero_of_collinear_triple hcol
  have hz_xy : (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (y : ℝ²)] :=
    mem_line_of_det_zero_nonvert hxy0 hdet
  have hz_xq : (z : ℝ²) ∈ line[ℝ, (x : ℝ²), (q : ℝ²)] :=
    mem_line_of_barycentric (habd (x, q, z) hxqz).1 (habd (x, q, z) hxqz).2.1
  have e1 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (y : ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hz_xy hxz_ne
  have e2 : line[ℝ, (x : ℝ²), (z : ℝ²)] = line[ℝ, (x : ℝ²), (q : ℝ²)] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hz_xq hxz_ne
  have heq : (x, y, p) = (x, q, z) :=
    hinj (Finset.mem_coe.mpr hxyp) (Finset.mem_coe.mpr hxqz) (e1.symm.trans e2)
  have hpz : p = z := congrArg (fun t => t.2.2) heq
  subst hpz
  rw [(habd (x, y, p) hxyp).2.2]
  apply Units.ext
  have ha_ne : (a x p : ℝ) ≠ 0 := (a x p).ne_zero
  have hb_ne : (b y p : ℝ) ≠ 0 := (b y p).ne_zero
  push_cast
  field_simp [ha_ne, hb_ne]

lemma menelaus_ratio_neg_one {S : Finset ℝ²} {T₂ : Finset (S × S × S)}
    {a b d : S → S → ℝˣ}
    (habd : ∀ e ∈ T₂, (a e.1 e.2.2 : ℝ) + (b e.2.1 e.2.2 : ℝ) = 1 ∧
      (a e.1 e.2.2 : ℝ) • (e.1 : ℝ²) + (b e.2.1 e.2.2 : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²) ∧
      d e.1 e.2.1 = b e.2.1 e.2.2 / a e.1 e.2.2)
    {x y z p q r : S}
    (hxyp : (x, y, p) ∈ T₂) (hxqz : (x, q, z) ∈ T₂) (hryz : (r, y, z) ∈ T₂)
    (hxy0 : (x : ℝ²) 0 ≠ (y : ℝ²) 0)
    (hncol_xyz : ¬ Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²))
    (hcol_pqr : Collinear ℝ ({(p : ℝ²), (q : ℝ²), (r : ℝ²)} : Set ℝ²)) :
    a x z * d x y / b y z = -1 := by
  obtain ⟨hs1, hpt1, hdxy⟩ := habd (x, y, p) hxyp
  obtain ⟨hs2, hpt2, _⟩ := habd (x, q, z) hxqz
  obtain ⟨hs3, hpt3, _⟩ := habd (r, y, z) hryz
  have hp0 : (p : ℝ²) 0 = (a x p : ℝ) * (x : ℝ²) 0 + (b y p : ℝ) * (y : ℝ²) 0 :=
    (congrArg (fun u : ℝ² => u 0) hpt1).symm
  have hp1 : (p : ℝ²) 1 = (a x p : ℝ) * (x : ℝ²) 1 + (b y p : ℝ) * (y : ℝ²) 1 :=
    (congrArg (fun u : ℝ² => u 1) hpt1).symm
  have hq0 : (b q z : ℝ) * (q : ℝ²) 0 = (z : ℝ²) 0 - (a x z : ℝ) * (x : ℝ²) 0 := by
    have h := congrArg (fun u : ℝ² => u 0) hpt2
    change (a x z : ℝ) * (x : ℝ²) 0 + (b q z : ℝ) * (q : ℝ²) 0 = (z : ℝ²) 0 at h
    linarith
  have hq1 : (b q z : ℝ) * (q : ℝ²) 1 = (z : ℝ²) 1 - (a x z : ℝ) * (x : ℝ²) 1 := by
    have h := congrArg (fun u : ℝ² => u 1) hpt2
    change (a x z : ℝ) * (x : ℝ²) 1 + (b q z : ℝ) * (q : ℝ²) 1 = (z : ℝ²) 1 at h
    linarith
  have hr0 : (a r z : ℝ) * (r : ℝ²) 0 = (z : ℝ²) 0 - (b y z : ℝ) * (y : ℝ²) 0 := by
    have h := congrArg (fun u : ℝ² => u 0) hpt3
    change (a r z : ℝ) * (r : ℝ²) 0 + (b y z : ℝ) * (y : ℝ²) 0 = (z : ℝ²) 0 at h
    linarith
  have hr1 : (a r z : ℝ) * (r : ℝ²) 1 = (z : ℝ²) 1 - (b y z : ℝ) * (y : ℝ²) 1 := by
    have h := congrArg (fun u : ℝ² => u 1) hpt3
    change (a r z : ℝ) * (r : ℝ²) 1 + (b y z : ℝ) * (y : ℝ²) 1 = (z : ℝ²) 1 at h
    linarith
  have hdet_pqr : ((q : ℝ²) 0 - (p : ℝ²) 0) * ((r : ℝ²) 1 - (p : ℝ²) 1) -
      ((q : ℝ²) 1 - (p : ℝ²) 1) * ((r : ℝ²) 0 - (p : ℝ²) 0) = 0 :=
    det_zero_of_collinear_triple hcol_pqr
  have hscaled : ((b q z : ℝ) * (q : ℝ²) 0 - (b q z : ℝ) * (p : ℝ²) 0) *
      ((a r z : ℝ) * (r : ℝ²) 1 - (a r z : ℝ) * (p : ℝ²) 1) -
      ((b q z : ℝ) * (q : ℝ²) 1 - (b q z : ℝ) * (p : ℝ²) 1) *
      ((a r z : ℝ) * (r : ℝ²) 0 - (a r z : ℝ) * (p : ℝ²) 0) = 0 := by
    linear_combination (b q z : ℝ) * (a r z : ℝ) * hdet_pqr
  rw [hq0, hq1, hr0, hr1, hp0, hp1] at hscaled
  have hbyp : (b y p : ℝ) = 1 - (a x p : ℝ) := by linarith
  have hbqz : (b q z : ℝ) = 1 - (a x z : ℝ) := by linarith
  have harz : (a r z : ℝ) = 1 - (b y z : ℝ) := by linarith
  have hfact : ((b y z : ℝ) * (a x p : ℝ) + (a x z : ℝ) * (b y p : ℝ)) *
      (((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) -
        ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0)) = 0 := by
    rw [hbyp] at hscaled ⊢
    rw [hbqz, harz] at hscaled
    linear_combination hscaled
  have hdet_ne : ((y : ℝ²) 0 - (x : ℝ²) 0) * ((z : ℝ²) 1 - (x : ℝ²) 1) -
      ((y : ℝ²) 1 - (x : ℝ²) 1) * ((z : ℝ²) 0 - (x : ℝ²) 0) ≠ 0 :=
    det_ne_zero_of_not_collinear hxy0 hncol_xyz
  have hsum_zero : (b y z : ℝ) * (a x p : ℝ) + (a x z : ℝ) * (b y p : ℝ) = 0 :=
    (mul_eq_zero.mp hfact).resolve_right hdet_ne
  rw [hdxy]
  apply Units.ext
  have ha_ne : (a x p : ℝ) ≠ 0 := (a x p).ne_zero
  have hb_ne : (b y z : ℝ) ≠ 0 := (b y z).ne_zero
  push_cast
  field_simp [ha_ne, hb_ne]
  linarith

/- ### Section 3. Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1.H3 := by
  intro hcol hcr η₀ hη₀
  by_cases hη_ge : 1 / 12 ≤ η₀
  · refine ⟨0, 1, zero_lt_one, 1, ?_⟩
    intro S hS _ T₂ _ hT₂card hinj hel _ _ _ _
    exfalso
    let A := T₂.image (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)])
    have hAT : A.card = T₂.card := Finset.card_image_of_injOn hinj
    have hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
      intro L hL
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hL
      exact (hel e he).2.2.2.1
    have h12 : 12 * A.card ≤ S.card * (S.card - 1) := four_line_pair_bound hA4
    have hlt_sq : 12 * T₂.card < S.card ^ 2 := by
      rw [← hAT]
      have hsub_lt : S.card - 1 < S.card := by omega
      have hmul : S.card * (S.card - 1) < S.card * S.card :=
        Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)
      linarith [show S.card * S.card = S.card ^ 2 by ring]
    have hltR : (12 : ℝ) * (T₂.card : ℝ) < (S.card : ℝ) ^ 2 := by exact_mod_cast hlt_sq
    nlinarith
  · push Not at hη_ge
    let μ : ℝ := η₀ / 54
    have hμ_pos : 0 < μ := by dsimp [μ]; positivity
    have hμ_lt : μ < 1 / 648 := by dsimp [μ]; linarith
    obtain ⟨k₀, η, hη, N₂, hH2⟩ := hcr μ hμ_pos hμ_lt
    refine ⟨k₀ + 2, η, hη, max 1 N₂, ?_⟩
    intro S hS hcap T₂ hED hT₂card hinj hel a b d habd
    have hN2 : N₂ ≤ S.card := (le_max_right 1 N₂).trans hS
    obtain ⟨U, hUT₂, hUcard, ⟨c, hc⟩, hUdeg⟩ :=
      hcol η₀ hη₀ S T₂ hT₂card
        (fun e he => ⟨(hel e he).1, (hel e he).2.1, (hel e he).2.2.1⟩)
    have hEDU : ExplicitDisjoint U :=
      ⟨fun _ _ _ _ h1 h2 => hED.inj₀ (hUT₂ h1) (hUT₂ h2),
       fun _ _ _ _ h1 h2 => hED.inj₁ (hUT₂ h1) (hUT₂ h2),
       fun _ _ _ _ h1 h2 => hED.inj₂ (hUT₂ h1) (hUT₂ h2)⟩
    have hUgeom : ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
        (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 1 ∧
        (e.1 : ℝ²) 0 - (e.1 : ℝ²) 1 ≠ (e.2.1 : ℝ²) 0 - (e.2.1 : ℝ²) 1 := by
      intro e heU
      have heT := hUT₂ heU
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hel e heT
      have hmem := mem_line_of_barycentric (habd e heT).1 (habd e heT).2.1
      exact ⟨h1, h2, h3, h4, hmem, h5, h6, h7⟩
    obtain ⟨T, hTU, hTcard, K₀, hK₀card, hK₀prop⟩ :=
      hH2 S hN2 hcap U hEDU hUcard (hinj.mono (Finset.coe_subset.mpr hUT₂)) hUgeom ⟨c, hc⟩ hUdeg
    have hTT₂ : T ⊆ T₂ := hTU.trans hUT₂
    let toUnit : ℝ → ℝˣ := fun v => if hv : v ≠ 0 then Units.mk0 v hv else 1
    let K : Finset ℝˣ := insert 1 (insert (-1) (K₀.image toUnit))
    have hKcard : K.card ≤ k₀ + 2 := by
      calc
        K.card ≤ (insert (-1) (K₀.image toUnit)).card + 1 := Finset.card_insert_le _ _
        _ ≤ (K₀.image toUnit).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ K₀.card + 2 := by linarith [Finset.card_image_le (f := toUnit) (s := K₀)]
        _ ≤ k₀ + 2 := Nat.add_le_add_right hK₀card 2
    refine ⟨T, hTT₂, hTcard, K, hKcard, ?_⟩
    intro x y z ⟨p, hxyp⟩ ⟨q, hxqz⟩ ⟨r, hryz⟩
    have hxyp2 := hTT₂ hxyp
    have hxqz2 := hTT₂ hxqz
    have hryz2 := hTT₂ hryz
    have hxy0 : (x : ℝ²) 0 ≠ (y : ℝ²) 0 := (hel (x, y, p) hxyp2).2.2.2.2.1
    by_cases hcol_xyz : Collinear ℝ ({(x : ℝ²), (y : ℝ²), (z : ℝ²)} : Set ℝ²)
    · have hxz_ne : (x : ℝ²) ≠ (z : ℝ²) := by
        intro hEq
        have hcx : c x = 0 := (hc (x, y, p) (hTU hxyp)).1
        have hcz : c z = 2 := (hc (x, q, z) (hTU hxqz)).2.2
        have hxzS : x = z := Subtype.ext hEq
        rw [hxzS] at hcx
        exact absurd (hcx.symm.trans hcz) (by decide)
      rw [collinear_triangle_ratio_one hinj habd hxyp2 hxqz2 hxy0 hxz_ne hcol_xyz]
      exact Finset.mem_insert_self _ _
    · by_cases hcol_pqr : Collinear ℝ ({(p : ℝ²), (q : ℝ²), (r : ℝ²)} : Set ℝ²)
      · rw [menelaus_ratio_neg_one habd hxyp2 hxqz2 hryz2 hxy0 hcol_xyz hcol_pqr]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · have hval_mem :
            (((q : ℝ²) 0 - (z : ℝ²) 0) / ((q : ℝ²) 0 - (x : ℝ²) 0)) *
              (((p : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (p : ℝ²) 0)) /
              (((z : ℝ²) 0 - (r : ℝ²) 0) / ((y : ℝ²) 0 - (r : ℝ²) 0)) ∈ K₀ :=
          hK₀prop x y z p q r hxyp hxqz hryz hcol_xyz hcol_pqr
        obtain ⟨haxp, hbyp⟩ := barycentric_formulas hxy0 (habd (x, y, p) hxyp2).1 (habd (x, y, p) hxyp2).2.1
        obtain ⟨haxz, _⟩ := barycentric_formulas (hel (x, q, z) hxqz2).2.2.2.2.1
          (habd (x, q, z) hxqz2).1 (habd (x, q, z) hxqz2).2.1
        obtain ⟨_, hbyz⟩ := barycentric_formulas (hel (r, y, z) hryz2).2.2.2.2.1
          (habd (r, y, z) hryz2).1 (habd (r, y, z) hryz2).2.1
        have hdx_xy : (y : ℝ²) 0 - (x : ℝ²) 0 ≠ 0 := sub_ne_zero.mpr hxy0.symm
        have hyp_ne : (y : ℝ²) 0 - (p : ℝ²) 0 ≠ 0 := by
          intro h0
          apply (a x p).ne_zero
          rw [haxp, h0, zero_div]
        have hdxy_eq : (d x y : ℝ) = ((p : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (p : ℝ²) 0) := by
          rw [(habd (x, y, p) hxyp2).2.2]
          push_cast
          rw [hbyp, haxp]
          field_simp [hdx_xy, hyp_ne]
        set u : ℝˣ := a x z * d x y / b y z
        have hu_val : (u : ℝ) =
            (((q : ℝ²) 0 - (z : ℝ²) 0) / ((q : ℝ²) 0 - (x : ℝ²) 0)) *
              (((p : ℝ²) 0 - (x : ℝ²) 0) / ((y : ℝ²) 0 - (p : ℝ²) 0)) /
              (((z : ℝ²) 0 - (r : ℝ²) 0) / ((y : ℝ²) 0 - (r : ℝ²) 0)) := by
          dsimp [u]
          push_cast
          rw [haxz, hdxy_eq, hbyz]
        have htoU : toUnit (u : ℝ) = u := by
          dsimp [toUnit]
          rw [dif_pos u.ne_zero]
          exact Units.ext rfl
        refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
        exact Finset.mem_image.mpr ⟨(u : ℝ), hu_val ▸ hval_mem, htoU⟩

end OMA.R_Erdos101_erdos_101_R2_H1_R3_H2_R1_H2_R1_H3_R3
