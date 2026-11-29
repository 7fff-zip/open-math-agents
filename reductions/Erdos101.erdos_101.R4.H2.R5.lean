import OMAReductions.R_Erdos101_erdos_101_R4

-- Reduction Erdos101.erdos_101.R4.H2.R5 of step Erdos101.erdos_101.R4.H2

/-!
# Four-Partite Turán Cutoff (`η ≤ 1 / 16`), General-Position `K_{2, 2}` Quadrangles, and Cubic Exclusion (`R4.H2.R5`)

Target `OMA.R_Erdos101_erdos_101_R4.H2` asks to rule out quadratically many four-partite rainbow
four-point lines `A` (`|A| ≥ η |V|²`) across pairwise-disjoint linear-sized parts
`V0, V1, V2, V3 ⊆ V` in a five-free planar set `V ⊆ ℝ²`.

We prove unconditionally:
1. **Sharp four-partite Turán cutoff (`1 / 16 < η` settled unconditionally)**:
   pair-projection injectivity gives `A.card ≤ V0.card * V1.card` and `A.card ≤ V2.card * V3.card`,
   while pairwise disjointness gives `V0.card + V1.card + V2.card + V3.card ≤ V.card`. AM-GM across
   the four parts yields `16 * A.card ≤ V.card ^ 2` unconditionally, settling `R4.H2` for all
   `1 / 16 < η` (sharpening the Steiner `1 / 12` bound).
2. **Quartic general-position rainbow `K_{2, 2}` quadrangle family (`H1` + `rainbow_k22_quadrangle`)**:
   in the remaining regime `0 < η ≤ 1 / 16`, `A` bijects onto a bipartite graph `E ⊆ V0 ×ˢ V1` of
   size `|A|`. Double Cauchy-Schwarz (`H1`) yields at least `(η ^ 4 / 8) * |V|⁴` ordered `K_{2, 2}`
   butterflies `((u0, u1), (v0, v1)) ∈ V0.offDiag ×ˢ V1.offDiag`, and rainbow uniqueness forces
   every such butterfly to be a strict general-position quadrangle (no three of `{u0, u1, v0, v1}`
   collinear) spanning `4` pairwise distinct rainbow four-point lines in `A`.
3. **Real algebraic Bézout cubic curve exclusion (`four_lines_le_deg_of_deg_le_three`)**:
   any nonzero polynomial `P ∈ ℝ[X, Y]` of `totalDegree ≤ 3` vanishes on all four `V`-points of at
   most `3` rainbow lines in `A`.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R5

open EuclideanGeometry
open scoped Classical Finset

/-- Quantitative bipartite `K_{2, 2}` butterfly lower bound: any bipartite graph `E ⊆ X ×ˢ Y` on
parts of size `≤ n` with `|E| ≥ η n²` contains at least `(η ^ 4 / 8) n⁴` ordered `K_{2, 2}`
butterflies once `n` is sufficiently large. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (n : ℕ) (X Y : Finset ℝ²) (E : Finset (ℝ² × ℝ²)),
      N ≤ n → X.card ≤ n → Y.card ≤ n →
      E ⊆ X ×ˢ Y →
      η * (n : ℝ) ^ 2 ≤ (E.card : ℝ) →
      (η ^ 4 / 8) * (n : ℝ) ^ 4 ≤
        (((X.offDiag ×ˢ Y.offDiag).filter (fun pq =>
          (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧
          (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E)).card : ℝ)

/-- Core: in the four-partite Turán regime `0 < η ≤ 1 / 16`, no sufficiently large five-free
configuration `(V, V0, V1, V2, V3, A)` equipped with cross-part product caps, `16 |A| ≤ |V|²`,
`(η ^ 4 / 8) |V|⁴` strict general-position rainbow `K_{2, 2}` quadrangles `K`, and Bézout cubic
curve exclusion supports `|A| ≥ η |V|²` rainbow four-point lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 16 → ∃ N : ℕ,
    ∀ (V V0 V1 V2 V3 : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
      (K : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²))),
      N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      V0.card + V1.card + V2.card + V3.card ≤ V.card →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      A.card ≤ V0.card * V1.card →
      A.card ≤ V2.card * V3.card →
      16 * A.card ≤ V.card ^ 2 →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        (V0.filter (fun p => p ∈ L)).card = 1 ∧
        (V1.filter (fun p => p ∈ L)).card = 1 ∧
        (V2.filter (fun p => p ∈ L)).card = 1 ∧
        (V3.filter (fun p => p ∈ L)).card = 1) →
      (∀ p ∈ V0 ∪ V1 ∪ V2 ∪ V3, η * (V.card : ℝ) ≤ (A.filter (fun L => p ∈ L)).card) →
      K ⊆ V0.offDiag ×ˢ V1.offDiag →
      (η ^ 4 / 8) * (V.card : ℝ) ^ 4 ≤ (K.card : ℝ) →
      (∀ pq ∈ K,
        let u0 := pq.1.1; let u1 := pq.1.2; let v0 := pq.2.1; let v1 := pq.2.2
        line[ℝ, u0, v0] ∈ A ∧ line[ℝ, u0, v1] ∈ A ∧
        line[ℝ, u1, v0] ∈ A ∧ line[ℝ, u1, v1] ∈ A ∧
        ({line[ℝ, u0, v0], line[ℝ, u0, v1], line[ℝ, u1, v0], line[ℝ, u1, v1]} :
          Finset (AffineSubspace ℝ ℝ²)).card = 4 ∧
        ¬ Collinear ℝ ({u0, u1, v0} : Set ℝ²) ∧
        ¬ Collinear ℝ ({u0, u1, v1} : Set ℝ²) ∧
        ¬ Collinear ℝ ({u0, v0, v1} : Set ℝ²) ∧
        ¬ Collinear ℝ ({u1, v0, v1} : Set ℝ²)) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (A.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      (A.card : ℝ) < η * (V.card : ℝ) ^ 2

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

/-- Rainbow pair-projection bound: disjoint parts `X, Y` meeting each line of `A` once satisfy
`A.card ≤ X.card * Y.card`. -/
lemma rainbow_part_prod_bound {V X Y : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hXY : Disjoint X Y)
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hX1 : ∀ L ∈ A, (X.filter (fun p => p ∈ L)).card = 1)
    (hY1 : ∀ L ∈ A, (Y.filter (fun p => p ∈ L)).card = 1) :
    A.card ≤ X.card * Y.card := by
  let crossOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (X.filter (fun p => p ∈ L)) ×ˢ (Y.filter (fun q => q ∈ L))
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint crossOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1⟩ := Finset.mem_product.mp h1
    obtain ⟨hp2, hq2⟩ := Finset.mem_product.mp h2
    have hpq_ne : pq.1 ≠ pq.2 := fun heq =>
      Finset.disjoint_left.mp hXY (Finset.mem_filter.mp hp1).1 (heq ▸ (Finset.mem_filter.mp hq1).1)
    have e1 := line_through (hA4 L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hA4 L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard1 : ∀ L ∈ A, (crossOf L).card = 1 := by
    intro L hL
    dsimp [crossOf]
    rw [Finset.card_product, hX1 L hL, hY1 L hL]
  have hsub : A.biUnion crossOf ⊆ X ×ˢ Y := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp hpqL
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1⟩
  calc
    A.card = ∑ L ∈ A, (crossOf L).card := by
      rw [Finset.sum_congr rfl hcard1, Finset.sum_const, smul_eq_mul, mul_one]
    _ = (A.biUnion crossOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (X ×ˢ Y).card := Finset.card_le_card hsub
    _ = X.card * Y.card := Finset.card_product X Y

lemma four_disjoint_sum_le {V V0 V1 V2 V3 : Finset ℝ²}
    (s0 : V0 ⊆ V) (s1 : V1 ⊆ V) (s2 : V2 ⊆ V) (s3 : V3 ⊆ V)
    (d01 : Disjoint V0 V1) (d02 : Disjoint V0 V2) (d03 : Disjoint V0 V3)
    (d12 : Disjoint V1 V2) (d13 : Disjoint V1 V3) (d23 : Disjoint V2 V3) :
    V0.card + V1.card + V2.card + V3.card ≤ V.card := by
  have hd_01_23 : Disjoint (V0 ∪ V1) (V2 ∪ V3) :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨d02, d03⟩, Finset.disjoint_union_right.mpr ⟨d12, d13⟩⟩
  have hsub : (V0 ∪ V1) ∪ (V2 ∪ V3) ⊆ V :=
    Finset.union_subset (Finset.union_subset s0 s1) (Finset.union_subset s2 s3)
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd_01_23,
    Finset.card_union_of_disjoint d01, Finset.card_union_of_disjoint d23] at hle
  omega

/-- Sharp four-partite Turán bound: `16 * A.card ≤ V.card ^ 2`. -/
lemma four_partite_turan_bound {a s0 s1 s2 s3 n : ℕ}
    (h01 : a ≤ s0 * s1) (h23 : a ≤ s2 * s3) (hsum : s0 + s1 + s2 + s3 ≤ n) :
    16 * a ≤ n ^ 2 := by
  have ha01 : (a : ℝ) ≤ (s0 : ℝ) * (s1 : ℝ) := by exact_mod_cast h01
  have ha23 : (a : ℝ) ≤ (s2 : ℝ) * (s3 : ℝ) := by exact_mod_cast h23
  have hsum_r : (s0 : ℝ) + (s1 : ℝ) + (s2 : ℝ) + (s3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsum
  have h4_01 : 4 * (a : ℝ) ≤ ((s0 : ℝ) + (s1 : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg ((s0 : ℝ) - (s1 : ℝ))]
  have h4_23 : 4 * (a : ℝ) ≤ ((s2 : ℝ) + (s3 : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg ((s2 : ℝ) - (s3 : ℝ))]
  have h16_r : 16 * (a : ℝ) ≤ (n : ℝ) ^ 2 := by
    by_cases hhalf : 2 * ((s0 : ℝ) + (s1 : ℝ)) ≤ (n : ℝ)
    · have hsq : (2 * ((s0 : ℝ) + (s1 : ℝ))) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf 2
      nlinarith
    · push Not at hhalf
      have hhalf2 : 2 * ((s2 : ℝ) + (s3 : ℝ)) ≤ (n : ℝ) := by linarith
      have hsq : (2 * ((s2 : ℝ) + (s3 : ℝ))) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf2 2
      nlinarith
  exact_mod_cast h16_r

/-- Bijection between `A` and its `(V0, V1)` rainbow edge set `E`. -/
lemma rainbow_edges_card_eq {V V0 V1 : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (d01 : Disjoint V0 V1)
    (hA4 : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (h0 : ∀ L ∈ A, (V0.filter (fun p => p ∈ L)).card = 1)
    (h1 : ∀ L ∈ A, (V1.filter (fun p => p ∈ L)).card = 1) :
    (((V0 ×ˢ V1).filter (fun uv => line[ℝ, uv.1, uv.2] ∈ A)).card) = A.card := by
  have hgen : ∀ (inst : DecidablePred (fun uv : ℝ² × ℝ² => line[ℝ, uv.1, uv.2] ∈ A)),
      (@Finset.filter (ℝ² × ℝ²) _ inst (V0 ×ˢ V1)).card = A.card := by
    intro inst
    let E := @Finset.filter (ℝ² × ℝ²) (fun uv => line[ℝ, uv.1, uv.2] ∈ A) inst (V0 ×ˢ V1)
    let f : ℝ² × ℝ² → AffineSubspace ℝ ℝ² := fun uv => line[ℝ, uv.1, uv.2]
    have hinj : Set.InjOn f (E : Set (ℝ² × ℝ²)) := by
      intro uv1 huv1 uv2 huv2 heq
      obtain ⟨huv1_prod, hL1A⟩ := (@Finset.mem_filter _ _ inst (V0 ×ˢ V1) uv1).mp huv1
      obtain ⟨huv2_prod, _⟩ := (@Finset.mem_filter _ _ inst (V0 ×ˢ V1) uv2).mp huv2
      obtain ⟨hu1_0, hv1_1⟩ := Finset.mem_product.mp huv1_prod
      obtain ⟨hu2_0, hv2_1⟩ := Finset.mem_product.mp huv2_prod
      let L := line[ℝ, uv1.1, uv1.2]
      change L = line[ℝ, uv2.1, uv2.2] at heq
      have hu1_f : uv1.1 ∈ V0.filter (fun p => p ∈ L) :=
        Finset.mem_filter.mpr ⟨hu1_0, left_mem_affineSpan_pair ℝ uv1.1 uv1.2⟩
      have hu2_f : uv2.1 ∈ V0.filter (fun p => p ∈ L) :=
        Finset.mem_filter.mpr ⟨hu2_0, heq.symm ▸ left_mem_affineSpan_pair ℝ uv2.1 uv2.2⟩
      have hv1_f : uv1.2 ∈ V1.filter (fun p => p ∈ L) :=
        Finset.mem_filter.mpr ⟨hv1_1, right_mem_affineSpan_pair ℝ uv1.1 uv1.2⟩
      have hv2_f : uv2.2 ∈ V1.filter (fun p => p ∈ L) :=
        Finset.mem_filter.mpr ⟨hv2_1, heq.symm ▸ right_mem_affineSpan_pair ℝ uv2.1 uv2.2⟩
      have heq_u : uv1.1 = uv2.1 :=
        Finset.card_le_one.mp (h0 L hL1A).le _ hu1_f _ hu2_f
      have heq_v : uv1.2 = uv2.2 :=
        Finset.card_le_one.mp (h1 L hL1A).le _ hv1_f _ hv2_f
      exact Prod.ext heq_u heq_v
    have himg : E.image f = A := by
      ext L
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨uv, huv, rfl⟩
        exact ((@Finset.mem_filter _ _ inst (V0 ×ˢ V1) uv).mp huv).2
      · intro hLA
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (h0 L hLA)
        obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp (h1 L hLA)
        have hu_mem : u ∈ V0.filter (fun p => p ∈ L) := by rw [hu_eq]; exact Finset.mem_singleton_self u
        have hv_mem : v ∈ V1.filter (fun p => p ∈ L) := by rw [hv_eq]; exact Finset.mem_singleton_self v
        obtain ⟨hu0, huL⟩ := Finset.mem_filter.mp hu_mem
        obtain ⟨hv1, hvL⟩ := Finset.mem_filter.mp hv_mem
        have huv_ne : u ≠ v := fun h => Finset.disjoint_left.mp d01 hu0 (h ▸ hv1)
        have hLuv : line[ℝ, u, v] = L := line_through (hA4 L hLA) huL hvL huv_ne
        exact ⟨(u, v), (@Finset.mem_filter _ _ inst (V0 ×ˢ V1) (u, v)).mpr
          ⟨Finset.mem_product.mpr ⟨hu0, hv1⟩, hLuv.symm ▸ hLA⟩, hLuv⟩
    exact (Finset.card_image_of_injOn hinj).symm.trans (congrArg Finset.card himg)
  exact hgen _

/-- If `a ≠ a'` both belong to `X`, `b ∉ X`, and `(X.filter (· ∈ line[ℝ, a, b])).card = 1`, then
`{a, a', b}` is strictly non-collinear. -/
lemma not_collinear_two_same_one_other {X : Finset ℝ²} {a a' b : ℝ²}
    (haX : a ∈ X) (ha'X : a' ∈ X) (haa' : a ≠ a') (hab : a ≠ b)
    (h1 : (X.filter (fun p => p ∈ line[ℝ, a, b])).card = 1) :
    ¬ Collinear ℝ ({a, a', b} : Set ℝ²) := by
  intro hcol
  rw [collinear_iff_of_mem (show a ∈ ({a, a', b} : Set ℝ²) by simp)] at hcol
  obtain ⟨w, hw⟩ := hcol
  obtain ⟨rb, hrb⟩ := hw b (by simp)
  obtain ⟨ra, hra⟩ := hw a' (by simp)
  have hrb_nz : rb ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_vadd] at hrb
    exact hab hrb.symm
  have ha'_lm : AffineMap.lineMap a b (ra / rb) = a' := by
    apply r2_ext
    · rw [lineMap_coord, hrb, hra, vadd_eq_add, vadd_eq_add]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hrb_nz]; ring
    · rw [lineMap_coord, hrb, hra, vadd_eq_add, vadd_eq_add]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hrb_nz]; ring
  have ha'_line : a' ∈ line[ℝ, a, b] :=
    mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ra / rb, ha'_lm⟩
  have ha_f : a ∈ X.filter (fun p => p ∈ line[ℝ, a, b]) :=
    Finset.mem_filter.mpr ⟨haX, left_mem_affineSpan_pair ℝ a b⟩
  have ha'_f : a' ∈ X.filter (fun p => p ∈ line[ℝ, a, b]) :=
    Finset.mem_filter.mpr ⟨ha'X, ha'_line⟩
  exact haa' (Finset.card_le_one.mp h1.le _ ha_f _ ha'_f)

lemma eval_line_poly (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) (t : ℝ) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).eval t =
      MvPolynomial.eval (fun i => (a + t • v) i) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q ihp ihq => simp only [map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p i ih =>
    simp only [map_mul, MvPolynomial.eval₂Hom_X', Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, MvPolynomial.eval_X, ih,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

lemma natDegree_line_poly_le (P : MvPolynomial (Fin 2) ℝ) (a v : ℝ²) :
    (MvPolynomial.eval₂Hom Polynomial.C
      (fun i : Fin 2 => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X) P).natDegree ≤
      P.totalDegree := by
  let u : Fin 2 → Polynomial ℝ :=
    fun i => Polynomial.C (a i) + Polynomial.C (v i) * Polynomial.X
  have hu : ∀ i : Fin 2, (u i).natDegree ≤ 1 := by
    intro i
    dsimp [u]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp)))
  change (MvPolynomial.eval₂Hom Polynomial.C u P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  rw [MvPolynomial.eval₂Hom_monomial]
  have h1 : (Polynomial.C (P.coeff d) * d.prod fun i e => u i ^ e).natDegree ≤
      (d.prod fun i e => u i ^ e).natDegree := (Polynomial.natDegree_mul_le).trans (by simp)
  have h2 : (d.prod fun i e => u i ^ e).natDegree ≤
      ∑ i ∈ d.support, (u i ^ d i).natDegree := by
    simpa [Finsupp.prod] using Polynomial.natDegree_prod_le d.support (fun i => u i ^ d i)
  have h3 : (∑ i ∈ d.support, (u i ^ d i).natDegree) ≤ ∑ i ∈ d.support, d i := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc
      (u i ^ d i).natDegree ≤ d i * (u i).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d i * 1 := Nat.mul_le_mul_left (d i) (hu i)
      _ = d i := Nat.mul_one _
  have h4 : (∑ i ∈ d.support, d i) ≤ P.totalDegree := by
    simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma sq_norm_pos_r2 {u v : ℝ²} (huv : u ≠ v) :
    0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
  by_contra! hle
  have h0 : v 0 = u 0 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  have h1 : v 1 = u 1 := by nlinarith [sq_nonneg (v 0 - u 0), sq_nonneg (v 1 - u 1)]
  exact huv (r2_ext h0.symm h1.symm)

lemma vanish_on_affine_line {F : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hF4 : F.card = 4) (hFL : ∀ p ∈ F, p ∈ L)
    {u v : ℝ²} (_hu : u ∈ F) (_hv : v ∈ F) (huv : u ≠ v)
    (hL_eq : line[ℝ, u, v] = L)
    {P : MvPolynomial (Fin 2) ℝ} (hd : P.totalDegree ≤ 3)
    (hvan : ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0) :
    ∀ x : ℝ², (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      MvPolynomial.eval (fun i => x i) P = 0 := by
  let dir : ℝ² := v - u
  let d : ℝ := (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2
  have hd_pos : 0 < d := sq_norm_pos_r2 huv
  have hd_nz : d ≠ 0 := hd_pos.ne'
  let tOf : ℝ² → ℝ := fun x => ((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) / d
  have hparam : ∀ x : ℝ²,
      (-(v 1 - u 1)) * (x 0 - u 0) + (v 0 - u 0) * (x 1 - u 1) = 0 →
      x = u + tOf x • dir := by
    intro x hx
    apply r2_ext
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination -(v 1 - u 1) * hx
    · simp only [dir, tOf, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hd_nz]
      dsimp only [d]
      linear_combination (v 0 - u 0) * hx
  have hon_F : ∀ p ∈ F, (-(v 1 - u 1)) * (p 0 - u 0) + (v 0 - u 0) * (p 1 - u 1) = 0 := by
    intro p hp
    have hp_line : p ∈ line[ℝ, u, v] := hL_eq.symm ▸ hFL p hp
    obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp_line
    rw [lineMap_coord u v t 0, lineMap_coord u v t 1]
    ring
  let g : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (u i) + Polynomial.C (dir i) * Polynomial.X) P
  have hg_zero : g = 0 := by
    by_contra hg0
    have hfinj : Set.InjOn tOf (F : Set ℝ²) := by
      intro p1 hp1 p2 hp2 heq
      have e1 := hparam p1 (hon_F p1 hp1)
      have e2 := hparam p2 (hon_F p2 hp2)
      rw [e1, e2, heq]
    let R : Finset ℝ := F.image tOf
    have hR_card : R.card = 4 := (Finset.card_image_of_injOn hfinj).trans hF4
    have hR_sub : R.val ⊆ g.roots := by
      intro t ht
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp ht
      rw [Polynomial.mem_roots hg0, Polynomial.IsRoot, eval_line_poly, ← hparam p (hon_F p hpF)]
      exact hvan p hpF
    have hle : R.card ≤ g.natDegree := by
      simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
    have hdeg : g.natDegree ≤ 3 := (natDegree_line_poly_le P u dir).trans hd
    omega
  intro x hx
  have hev : g.eval (tOf x) = 0 := by rw [hg_zero, Polynomial.eval_zero]
  rw [hparam x hx, ← eval_line_poly P u dir (tOf x)]
  exact hev

lemma four_lines_le_deg_of_deg_le_three {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {P : MvPolynomial (Fin 2) ℝ} {k : ℕ} (hP : P ≠ 0) (hk3 : k ≤ 3) (hd : P.totalDegree ≤ k) :
    (B.filter (fun L => ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ k := by
  suffices hmain : ∀ BF : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ BF, L ∈ B ∧ ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0) →
      BF.card ≤ k by
    have hgen : ∀ (inst : DecidablePred (fun L : AffineSubspace ℝ ℝ² =>
        ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)),
        (@Finset.filter (AffineSubspace ℝ ℝ²) _ inst B).card ≤ k :=
      fun inst => hmain _ (fun L hL => (@Finset.mem_filter _ _ inst B L).mp hL)
    exact hgen _
  intro BF hBF
  have hp0_ex : ∃ p0 : ℝ², MvPolynomial.eval (fun i => p0 i) P ≠ 0 := by
    by_contra! hall
    apply hP
    apply MvPolynomial.funext
    intro x
    rw [map_zero]
    let px : ℝ² := x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ)
    have hpx : (fun i : Fin 2 => px i) = x := by
      ext i; fin_cases i <;> simp [px]
    rw [← hpx]
    exact hall px
  obtain ⟨p0, hp0P⟩ := hp0_ex
  have hpairs : ∀ L ∈ BF, ∃ uv : ℝ² × ℝ²,
      uv.1 ∈ T.filter (fun p => p ∈ L) ∧ uv.2 ∈ T.filter (fun p => p ∈ L) ∧ uv.1 ≠ uv.2 := by
    intro L hL
    have hL4 := four_points (hB L (hBF L hL).1)
    have h1lt : 1 < (T.filter (fun p => p ∈ L)).card := by rw [hL4]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨(u, v), hu, hv, huv⟩
  choose uv huv1 huv2 huv_ne using hpairs
  let uOf : AffineSubspace ℝ ℝ² → ℝ² := fun L => if h : L ∈ BF then (uv L h).1 else 0
  let vOf : AffineSubspace ℝ ℝ² → ℝ² :=
    fun L => if h : L ∈ BF then (uv L h).2 else EuclideanSpace.single 0 1
  let n0 : AffineSubspace ℝ ℝ² → ℝ := fun L => -((vOf L) 1 - (uOf L) 1)
  let n1 : AffineSubspace ℝ ℝ² → ℝ := fun L => (vOf L) 0 - (uOf L) 0
  let c0 : AffineSubspace ℝ ℝ² → ℝ := fun L => n0 L * (uOf L) 0 + n1 L * (uOf L) 1
  let r : AffineSubspace ℝ ℝ² → ℝ := fun L => c0 L - (n0 L * p0 0 + n1 L * p0 1)
  have huv_mem : ∀ L (hL : L ∈ BF),
      uOf L ∈ T.filter (fun p => p ∈ L) ∧
      vOf L ∈ T.filter (fun p => p ∈ L) ∧ uOf L ≠ vOf L := by
    intro L hL
    dsimp [uOf, vOf]; rw [dif_pos hL, dif_pos hL]
    exact ⟨huv1 L hL, huv2 L hL, huv_ne L hL⟩
  have hline_van : ∀ L ∈ BF, ∀ x : ℝ², n0 L * x 0 + n1 L * x 1 = c0 L →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro L hL x hx
    obtain ⟨hLB, hLvan⟩ := hBF L hL
    have hL4 := hB L hLB
    obtain ⟨hu, hv, huv⟩ := huv_mem L hL
    have hLeq : line[ℝ, uOf L, vOf L] = L :=
      line_through hL4 (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 huv
    have hdet : (-((vOf L) 1 - (uOf L) 1)) * (x 0 - (uOf L) 0) +
        ((vOf L) 0 - (uOf L) 0) * (x 1 - (uOf L) 1) = 0 := by
      dsimp [n0, n1, c0] at hx; linarith
    exact vanish_on_affine_line (four_points hL4)
      (fun p hp => (Finset.mem_filter.mp hp).2) hu hv huv hLeq (hd.trans hk3)
      (fun p hp => hLvan p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2) x hdet
  have hr_nz : ∀ L ∈ BF, r L ≠ 0 := by
    intro L hL hr0
    have hon : n0 L * p0 0 + n1 L * p0 1 = c0 L := by dsimp [r] at hr0; linarith
    exact hp0P (hline_van L hL p0 hon)
  have hnorm_pos : ∀ L ∈ BF, 0 < (n0 L) ^ 2 + (n1 L) ^ 2 := by
    intro L hL
    obtain ⟨_, _, huv⟩ := huv_mem L hL
    have hd_pos := sq_norm_pos_r2 huv
    dsimp [n0, n1]; linarith
  let bad1 : Finset ℝ := BF.image (fun L => -n0 L / n1 L)
  let bad2 : Finset ℝ := (BF ×ˢ BF).image (fun LL =>
    (r LL.2 * n0 LL.1 - r LL.1 * n0 LL.2) / (r LL.1 * n1 LL.2 - r LL.2 * n1 LL.1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ L ∈ BF, n0 L + s * n1 L ≠ 0 := by
    intro L hL h0
    by_cases hn1_0 : n1 L = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hpos := hnorm_pos L hL
      rw [h0, hn1_0] at hpos; norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨L, hL, ?_⟩
      field_simp [hn1_0]; linarith
  let dir : ℝ² := EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ)
  have hdir0 : dir 0 = 1 := by simp [dir]
  have hdir1 : dir 1 = s := by simp [dir]
  let h : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C
    (fun i : Fin 2 => Polynomial.C (p0 i) + Polynomial.C (dir i) * Polynomial.X) P
  have hh_nz : h ≠ 0 := by
    intro hh0
    have hev : h.eval 0 = 0 := by rw [hh0, Polynomial.eval_zero]
    rw [eval_line_poly, zero_smul, add_zero] at hev
    exact hp0P hev
  let tval : AffineSubspace ℝ ℝ² → ℝ := fun L => r L / (n0 L + s * n1 L)
  have ht_inj : Set.InjOn tval (BF : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 hxy
    have hL1m : L1 ∈ BF := hL1
    have hL2m : L2 ∈ BF := hL2
    have hd1 := hden_nz L1 hL1m
    have hd2 := hden_nz L2 hL2m
    have hcross : r L1 * (n0 L2 + s * n1 L2) = r L2 * (n0 L1 + s * n1 L1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r L1 * n1 L2 - r L2 * n1 L1 = 0
    · have hnum : r L2 * n0 L1 - r L1 * n0 L2 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r L1 ≠ 0 := hr_nz L1 hL1m
      have hL14 := hB L1 (hBF L1 hL1m).1
      have hL24 := hB L2 (hBF L2 hL2m).1
      obtain ⟨hu1, hv1, huv1_ne⟩ := huv_mem L1 hL1m
      obtain ⟨hu2, hv2, huv2_ne⟩ := huv_mem L2 hL2m
      have hon_L2 : ∀ q : ℝ², n0 L1 * q 0 + n1 L1 * q 1 = c0 L1 → q ∈ L2 := by
        intro q hq
        have hid : r L1 * (n0 L2 * (q 0 - (uOf L2) 0) + n1 L2 * (q 1 - (uOf L2) 1)) = 0 := by
          have hq' : n0 L1 * q 0 + n1 L1 * q 1 - c0 L1 = 0 := by linarith
          dsimp only [r, c0] at hcoef hnum hq' ⊢
          linear_combination -(q 0 - p0 0) * hnum + (q 1 - p0 1) * hcoef +
            (n0 L2 * (uOf L2) 0 + n1 L2 * (uOf L2) 1 -
             (n0 L2 * p0 0 + n1 L2 * p0 1)) * hq'
        have hdet := (mul_eq_zero.mp hid).resolve_left hr1_nz
        have hd2_nz := (sq_norm_pos_r2 huv2_ne).ne'
        let tq : ℝ := ((q 0 - (uOf L2) 0) * ((vOf L2) 0 - (uOf L2) 0) +
            (q 1 - (uOf L2) 1) * ((vOf L2) 1 - (uOf L2) 1)) /
            (((vOf L2) 0 - (uOf L2) 0) ^ 2 + ((vOf L2) 1 - (uOf L2) 1) ^ 2)
        have hq_lm : AffineMap.lineMap (uOf L2) (vOf L2) tq = q := by
          apply r2_ext
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination ((vOf L2) 1 - (uOf L2) 1) * hdet
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination -((vOf L2) 0 - (uOf L2) 0) * hdet
        have hmem_span : q ∈ line[ℝ, uOf L2, vOf L2] :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tq, hq_lm⟩
        have hLeq2 : line[ℝ, uOf L2, vOf L2] = L2 :=
          line_through hL24 (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hv2).2 huv2_ne
        exact hLeq2 ▸ hmem_span
      have hu1_L2 : uOf L1 ∈ L2 := hon_L2 (uOf L1) (by dsimp [c0])
      have hv1_L2 : vOf L1 ∈ L2 := hon_L2 (vOf L1) (by dsimp [n0, n1, c0]; ring)
      have e1 := line_through hL14 (Finset.mem_filter.mp hu1).2
        (Finset.mem_filter.mp hv1).2 huv1_ne
      have e2 := line_through hL24 hu1_L2 hv1_L2 huv1_ne
      exact e1.symm.trans e2
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(L1, L2), Finset.mem_product.mpr ⟨hL1m, hL2m⟩, ?_⟩
      dsimp
      field_simp [hcoef]
      linarith
  let rootsF : Finset ℝ := BF.image tval
  have hroots_card : rootsF.card = BF.card := Finset.card_image_of_injOn ht_inj
  have hroots_sub : rootsF.val ⊆ h.roots := by
    intro t ht
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    apply hline_van L hL (p0 + tval L • dir)
    have hd_L := hden_nz L hL
    have ht_mul : tval L * (n0 L + s * n1 L) = r L := div_mul_cancel₀ _ hd_L
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1]
    have hexp : n0 L * (p0 0 + tval L * 1) + n1 L * (p0 1 + tval L * s) =
        n0 L * p0 0 + n1 L * p0 1 + tval L * (n0 L + s * n1 L) := by ring
    rw [hexp, ht_mul]
    dsimp [r]
    ring
  have hle : rootsF.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hroots_sub
  have hdeg : h.natDegree ≤ k := (natDegree_line_poly_le P p0 dir).trans hd
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4.H2 := by
  intro h1 h2 η hη
  by_cases hη_big : 1 / 16 < η
  · -- Unconditional four-partite Turán contradiction for η > 1 / 16
    refine ⟨1, fun V V0 V1 V2 V3 hV1 _ s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 _ _ _ _ A hA _ => ?_⟩
    have hprod01 : A.card ≤ V0.card * V1.card :=
      rainbow_part_prod_bound d01 (fun L hL => (hA L hL).1)
        (fun L hL => (hA L hL).2.1) (fun L hL => (hA L hL).2.2.1)
    have hprod23 : A.card ≤ V2.card * V3.card :=
      rainbow_part_prod_bound d23 (fun L hL => (hA L hL).1)
        (fun L hL => (hA L hL).2.2.2.1) (fun L hL => (hA L hL).2.2.2.2)
    have hsum := four_disjoint_sum_le s0 s1 s2 s3 d01 d02 d03 d12 d13 d23
    have h16 : 16 * A.card ≤ V.card ^ 2 := four_partite_turan_bound hprod01 hprod23 hsum
    have h16_r : 16 * (A.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by exact_mod_cast h16
    have hV1_r : (1 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hV1
    have hVsq_pos : (0 : ℝ) < (V.card : ℝ) ^ 2 := by positivity
    nlinarith
  · push Not at hη_big
    obtain ⟨N₁, hk22⟩ := h1 η hη
    obtain ⟨N₂, hcore⟩ := h2 η hη hη_big
    refine ⟨max N₁ N₂,
      fun V V0 V1 V2 V3 hV hnc s0 s1 s2 s3 d01 d02 d03 d12 d13 d23 c0 c1 c2 c3 A hA hdeg => ?_⟩
    by_contra! hge
    have hVN₁ : N₁ ≤ V.card := (le_max_left N₁ N₂).trans hV
    have hVN₂ : N₂ ≤ V.card := (le_max_right N₁ N₂).trans hV
    have hprod01 : A.card ≤ V0.card * V1.card :=
      rainbow_part_prod_bound d01 (fun L hL => (hA L hL).1)
        (fun L hL => (hA L hL).2.1) (fun L hL => (hA L hL).2.2.1)
    have hprod23 : A.card ≤ V2.card * V3.card :=
      rainbow_part_prod_bound d23 (fun L hL => (hA L hL).1)
        (fun L hL => (hA L hL).2.2.2.1) (fun L hL => (hA L hL).2.2.2.2)
    have hsum := four_disjoint_sum_le s0 s1 s2 s3 d01 d02 d03 d12 d13 d23
    have h16 : 16 * A.card ≤ V.card ^ 2 := four_partite_turan_bound hprod01 hprod23 hsum
    let E : Finset (ℝ² × ℝ²) := (V0 ×ˢ V1).filter (fun uv => line[ℝ, uv.1, uv.2] ∈ A)
    have hE_card : E.card = A.card :=
      rainbow_edges_card_eq d01 (fun L hL => (hA L hL).1)
        (fun L hL => (hA L hL).2.1) (fun L hL => (hA L hL).2.2.1)
    have hE_sub : E ⊆ V0 ×ˢ V1 := Finset.filter_subset _ _
    have hE_ge : η * (V.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by rw [hE_card]; exact hge
    let K : Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
      (V0.offDiag ×ˢ V1.offDiag).filter (fun pq =>
        (pq.1.1, pq.2.1) ∈ E ∧ (pq.1.1, pq.2.2) ∈ E ∧
        (pq.1.2, pq.2.1) ∈ E ∧ (pq.1.2, pq.2.2) ∈ E)
    have hK_sub : K ⊆ V0.offDiag ×ˢ V1.offDiag := Finset.filter_subset _ _
    have hK_card : (η ^ 4 / 8) * (V.card : ℝ) ^ 4 ≤ (K.card : ℝ) :=
      hk22 V.card V0 V1 E hVN₁ (Finset.card_le_card s0) (Finset.card_le_card s1) hE_sub hE_ge
    have hK_props : ∀ pq ∈ K,
        let u0 := pq.1.1; let u1 := pq.1.2; let v0 := pq.2.1; let v1 := pq.2.2
        line[ℝ, u0, v0] ∈ A ∧ line[ℝ, u0, v1] ∈ A ∧
        line[ℝ, u1, v0] ∈ A ∧ line[ℝ, u1, v1] ∈ A ∧
        ({line[ℝ, u0, v0], line[ℝ, u0, v1], line[ℝ, u1, v0], line[ℝ, u1, v1]} :
          Finset (AffineSubspace ℝ ℝ²)).card = 4 ∧
        ¬ Collinear ℝ ({u0, u1, v0} : Set ℝ²) ∧
        ¬ Collinear ℝ ({u0, u1, v1} : Set ℝ²) ∧
        ¬ Collinear ℝ ({u0, v0, v1} : Set ℝ²) ∧
        ¬ Collinear ℝ ({u1, v0, v1} : Set ℝ²) := by
      intro pq hpq
      obtain ⟨hpq_prod, h00E, h01E, h10E, h11E⟩ := Finset.mem_filter.mp hpq
      obtain ⟨hu_off, hv_off⟩ := Finset.mem_product.mp hpq_prod
      obtain ⟨hu0, hu1, hu_ne⟩ := Finset.mem_offDiag.mp hu_off
      obtain ⟨hv0, hv1, hv_ne⟩ := Finset.mem_offDiag.mp hv_off
      have hL00 : line[ℝ, pq.1.1, pq.2.1] ∈ A := (Finset.mem_filter.mp h00E).2
      have hL01 : line[ℝ, pq.1.1, pq.2.2] ∈ A := (Finset.mem_filter.mp h01E).2
      have hL10 : line[ℝ, pq.1.2, pq.2.1] ∈ A := (Finset.mem_filter.mp h10E).2
      have hL11 : line[ℝ, pq.1.2, pq.2.2] ∈ A := (Finset.mem_filter.mp h11E).2
      have hu0_ne_v0 : pq.1.1 ≠ pq.2.1 := fun h => Finset.disjoint_left.mp d01 hu0 (h ▸ hv0)
      have hu0_ne_v1 : pq.1.1 ≠ pq.2.2 := fun h => Finset.disjoint_left.mp d01 hu0 (h ▸ hv1)
      have hu1_ne_v0 : pq.1.2 ≠ pq.2.1 := fun h => Finset.disjoint_left.mp d01 hu1 (h ▸ hv0)
      have h_u_uniq : ∀ {L : AffineSubspace ℝ ℝ²}, L ∈ A →
          ∀ {a b : ℝ²}, a ∈ V0 → b ∈ V0 → a ∈ L → b ∈ L → a = b := by
        intro L hLA a b ha hb haL hbL
        exact Finset.card_le_one.mp (hA L hLA).2.1.le
          a (Finset.mem_filter.mpr ⟨ha, haL⟩) b (Finset.mem_filter.mpr ⟨hb, hbL⟩)
      have h_v_uniq : ∀ {L : AffineSubspace ℝ ℝ²}, L ∈ A →
          ∀ {a b : ℝ²}, a ∈ V1 → b ∈ V1 → a ∈ L → b ∈ L → a = b := by
        intro L hLA a b ha hb haL hbL
        exact Finset.card_le_one.mp (hA L hLA).2.2.1.le
          a (Finset.mem_filter.mpr ⟨ha, haL⟩) b (Finset.mem_filter.mpr ⟨hb, hbL⟩)
      have hne_00_01 : line[ℝ, pq.1.1, pq.2.1] ≠ line[ℝ, pq.1.1, pq.2.2] := fun heq =>
        hv_ne (h_v_uniq hL00 hv0 hv1 (right_mem_affineSpan_pair ..)
          (heq.symm ▸ right_mem_affineSpan_pair ..))
      have hne_00_10 : line[ℝ, pq.1.1, pq.2.1] ≠ line[ℝ, pq.1.2, pq.2.1] := fun heq =>
        hu_ne (h_u_uniq hL00 hu0 hu1 (left_mem_affineSpan_pair ..)
          (heq.symm ▸ left_mem_affineSpan_pair ..))
      have hne_00_11 : line[ℝ, pq.1.1, pq.2.1] ≠ line[ℝ, pq.1.2, pq.2.2] := fun heq =>
        hu_ne (h_u_uniq hL00 hu0 hu1 (left_mem_affineSpan_pair ..)
          (heq.symm ▸ left_mem_affineSpan_pair ..))
      have hne_01_10 : line[ℝ, pq.1.1, pq.2.2] ≠ line[ℝ, pq.1.2, pq.2.1] := fun heq =>
        hu_ne (h_u_uniq hL01 hu0 hu1 (left_mem_affineSpan_pair ..)
          (heq.symm ▸ left_mem_affineSpan_pair ..))
      have hne_01_11 : line[ℝ, pq.1.1, pq.2.2] ≠ line[ℝ, pq.1.2, pq.2.2] := fun heq =>
        hu_ne (h_u_uniq hL01 hu0 hu1 (left_mem_affineSpan_pair ..)
          (heq.symm ▸ left_mem_affineSpan_pair ..))
      have hne_10_11 : line[ℝ, pq.1.2, pq.2.1] ≠ line[ℝ, pq.1.2, pq.2.2] := fun heq =>
        hv_ne (h_v_uniq hL10 hv0 hv1 (right_mem_affineSpan_pair ..)
          (heq.symm ▸ right_mem_affineSpan_pair ..))
      have hcard4 : ({line[ℝ, pq.1.1, pq.2.1], line[ℝ, pq.1.1, pq.2.2],
          line[ℝ, pq.1.2, pq.2.1], line[ℝ, pq.1.2, pq.2.2]} :
          Finset (AffineSubspace ℝ ℝ²)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne_10_11]
        · simp [hne_01_10, hne_01_11]
        · simp [hne_00_01, hne_00_10, hne_00_11]
      have hnc1 : ¬ Collinear ℝ ({pq.1.1, pq.1.2, pq.2.1} : Set ℝ²) :=
        not_collinear_two_same_one_other hu0 hu1 hu_ne hu0_ne_v0 (hA _ hL00).2.1
      have hnc2 : ¬ Collinear ℝ ({pq.1.1, pq.1.2, pq.2.2} : Set ℝ²) :=
        not_collinear_two_same_one_other hu0 hu1 hu_ne hu0_ne_v1 (hA _ hL01).2.1
      have hnc3 : ¬ Collinear ℝ ({pq.1.1, pq.2.1, pq.2.2} : Set ℝ²) := by
        have hL_comm : line[ℝ, pq.2.1, pq.1.1] = line[ℝ, pq.1.1, pq.2.1] :=
          congrArg (affineSpan ℝ) (Set.pair_comm _ _)
        have h := not_collinear_two_same_one_other hv0 hv1 hv_ne hu0_ne_v0.symm
          (hL_comm ▸ (hA _ hL00).2.2.1)
        have hset : ({pq.2.1, pq.2.2, pq.1.1} : Set ℝ²) = {pq.1.1, pq.2.1, pq.2.2} := by
          ext x; simp; tauto
        rwa [hset] at h
      have hnc4 : ¬ Collinear ℝ ({pq.1.2, pq.2.1, pq.2.2} : Set ℝ²) := by
        have hL_comm : line[ℝ, pq.2.1, pq.1.2] = line[ℝ, pq.1.2, pq.2.1] :=
          congrArg (affineSpan ℝ) (Set.pair_comm _ _)
        have h := not_collinear_two_same_one_other hv0 hv1 hv_ne hu1_ne_v0.symm
          (hL_comm ▸ (hA _ hL10).2.2.1)
        have hset : ({pq.2.1, pq.2.2, pq.1.2} : Set ℝ²) = {pq.1.2, pq.2.1, pq.2.2} := by
          ext x; simp; tauto
        rwa [hset] at h
      exact ⟨hL00, hL01, hL10, hL11, hcard4, hnc1, hnc2, hnc3, hnc4⟩
    have hbezout : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (A.filter (fun L => ∀ p ∈ V, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
      fun P hP hd => four_lines_le_deg_of_deg_le_three (fun L hL => (hA L hL).1) hP le_rfl hd
    have hlt := hcore V V0 V1 V2 V3 A K hVN₂ hnc s0 s1 s2 s3 d01 d02 d03 d12 d13 d23
      hsum c0 c1 c2 c3 hprod01 hprod23 h16 hA hdeg hK_sub hK_card hK_props hbezout
    linarith

end OMA.R_Erdos101_erdos_101_R4_H2_R5
