import OMAReductions.R_Erdos101_erdos_101_R7

-- Reduction Erdos101.erdos_101.R7.H2.R4 of step Erdos101.erdos_101.R7.H2

/-!
# Rainbow Four-Web Regularization and Cubic Curve Exclusion for Four-Direction Pencils (`R7.H2.R4`)

Target `OMA.R_Erdos101_erdos_101_R7.H2` asks for subquadratic sparsity
`(linesWithPointsFor 4 U).ncard < η * |U|^2` of four-point lines in any sufficiently large
five-free planar set `U ⊆ ℝ²` supporting four distinct slopes `m : Fin 4 → ℝ` each carrying at
least `η * |U|` parallel `≥ 3`-point lines.

We prove unconditionally:
1. **Parallel-pencil `[3, 4]`-fiber pinching and `1 / 3` density threshold (`parallel_pencil_pinch`)**:
   under `NonCollinearFor 5 U`, every parallel fiber `{q ∈ U | q 1 = s * q 0 + c}` has cardinality
   at most `4`, and pairwise disjointness across `c ∈ C` yields `3 * C.card ≤ U.card`. In
   particular, `R7.H2` holds unconditionally whenever `1 / 3 < η`.
2. **Four-web product and Steiner pair-packing bounds (`four_web_card_le_prod`, `four_block_pair_packing`)**:
   any five-free four-point-block family `Q` on `W` satisfies `12 * Q.card ≤ W.card * (W.card - 1)`
   and `Q.card ≤ X.card * Y.card` across any two disjoint rainbow parts `X, Y`.
3. **Real algebraic cubic curve exclusion (`four_block_le_three_of_deg_le_three`)**:
   for any nonzero bivariate polynomial `P : MvPolynomial (Fin 2) ℝ` of `totalDegree ≤ 3`, at most
   `3` four-point blocks `F ∈ Q` can have `P` vanish at all four points of `F`.

This splits `R7.H2` into:
- `H1`: rainbow 4-web extraction (`Fin 4` first-moment `3 / 32`) combined with minimum-degree
  vertex peeling on 4-uniform hypergraphs `Q ⊆ U.powersetCard 4`.
- `H2`: subquadratic sparsity of minimum-degree rainbow 4-web four-point-line configurations inside
  a five-free point set `U` equipped with four `[3, 4]`-fiber parallel pencils (`η ≤ 1 / 3`),
  Steiner pair-packing, and cubic curve exclusion (`deg P ≤ 3 → ≤ 3` blocks).
-/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R4

open EuclideanGeometry OMA.R_Erdos101_erdos_101_R7
open scoped Classical Finset

/-- Rainbow 4-web extraction and minimum-degree regularization for dense 4-uniform hypergraphs. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (U : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      (∀ F ∈ Q, F ⊆ U ∧ F.card = 4) →
      η * (U.card : ℝ) ^ 2 ≤ Q.card →
      ∃ (U0 U1 U2 U3 : Finset ℝ²) (Q' : Finset (Finset ℝ²)),
        U0 ⊆ U ∧ U1 ⊆ U ∧ U2 ⊆ U ∧ U3 ⊆ U ∧ Q' ⊆ Q ∧
        Disjoint U0 U1 ∧ Disjoint U0 U2 ∧ Disjoint U0 U3 ∧
        Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3 ∧
        ρ * (U.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ F ∈ Q', F ⊆ U0 ∪ U1 ∪ U2 ∪ U3 ∧
          (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1) ∧
        ∀ p ∈ U0 ∪ U1 ∪ U2 ∪ U3,
          ρ * (U.card : ℝ) ≤ (Q'.filter (fun F => p ∈ F)).card

/-- Core: subquadratic sparsity of minimum-degree rainbow 4-web four-point-line configurations
inside a five-free planar set `U` carrying four `[3, 4]`-parallel pencils (`η ≤ 1 / 3`), Steiner
pair-packing, and degree-`≤ 3` algebraic curve exclusion. -/
def H2 : Prop :=
  ∀ η ρ : ℝ, 0 < η → η ≤ 1 / 3 → 0 < ρ → ∃ N : ℕ,
    ∀ (U U0 U1 U2 U3 : Finset ℝ²) (Q : Finset (Finset ℝ²)),
      let W := U0 ∪ U1 ∪ U2 ∪ U3
      N ≤ W.card →
      W ⊆ U →
      NonCollinearFor 5 (U : Set ℝ²) →
      Disjoint U0 U1 → Disjoint U0 U2 → Disjoint U0 U3 →
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      ∀ (m : Fin 4 → ℝ) (C : Fin 4 → Finset ℝ), Function.Injective m →
        (∀ k : Fin 4, η * (U.card : ℝ) ≤ (C k).card ∧ 3 * (C k).card ≤ U.card ∧
          ∀ c ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c)).card ∧
            (U.filter (fun q => q 1 = m k * q 0 + c)).card ≤ 4) →
        12 * Q.card ≤ W.card * (W.card - 1) →
        ρ * (U.card : ℝ) ≤ U0.card → ρ * (U.card : ℝ) ≤ U1.card →
        ρ * (U.card : ℝ) ≤ U2.card → ρ * (U.card : ℝ) ≤ U3.card →
        (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
          (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1 ∧
          ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L)) →
        (∀ p ∈ W, ρ * (U.card : ℝ) ≤ (Q.filter (fun F => p ∈ F)).card) →
        (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
          (Q.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
        (Q.card : ℝ) < ρ * (U.card : ℝ) ^ 2

lemma parallel_fiber_le_four {U : Finset ℝ²} (h5 : NonCollinearFor 5 (U : Set ℝ²)) (s c : ℝ) :
    (U.filter (fun q => q 1 = s * q 0 + c)).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ (U.filter (fun q => q 1 = s * q 0 + c)).card := by omega
  obtain ⟨G, hGsub, hG5⟩ := Finset.exists_subset_card_eq hge5
  have hGcol : Collinear ℝ (G : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c • EuclideanSpace.single 1 (1 : ℝ),
      EuclideanSpace.single 0 (1 : ℝ) + s • EuclideanSpace.single 1 (1 : ℝ), ?_⟩
    intro q hq
    have hqeq : q 1 = s * q 0 + c := (Finset.mem_filter.mp (hGsub hq)).2
    refine ⟨q 0, ?_⟩
    ext i; fin_cases i
    · simp
    · simp [hqeq]; ring
  exact h5 (G : Set ℝ²) (Finset.coe_subset.mpr (hGsub.trans (Finset.filter_subset _ U)))
    G.finite_toSet (by simpa [Set.ncard_coe_finset] using hG5) hGcol

lemma parallel_pencil_pinch {U : Finset ℝ²} (h5 : NonCollinearFor 5 (U : Set ℝ²))
    (s : ℝ) {C : Finset ℝ}
    (hC3 : ∀ c ∈ C, 3 ≤ (U.filter (fun q => q 1 = s * q 0 + c)).card) :
    3 * C.card ≤ U.card ∧
    ∀ c ∈ C, 3 ≤ (U.filter (fun q => q 1 = s * q 0 + c)).card ∧
      (U.filter (fun q => q 1 = s * q 0 + c)).card ≤ 4 := by
  let fib : ℝ → Finset ℝ² := fun c => U.filter (fun q => q 1 = s * q 0 + c)
  have hdisj : (C : Set ℝ).PairwiseDisjoint fib := by
    intro c1 _ c2 _ hne
    change Disjoint (fib c1) (fib c2)
    rw [Finset.disjoint_left]
    intro q h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    exact hne (by linarith)
  have hsub : C.biUnion fib ⊆ U := by
    intro q hq
    obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqc).1
  have hcard_le : 3 * C.card ≤ U.card := by
    calc
      3 * C.card = ∑ _c ∈ C, 3 := by simp [mul_comm]
      _ ≤ ∑ c ∈ C, (fib c).card := Finset.sum_le_sum hC3
      _ = (C.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ U.card := Finset.card_le_card hsub
  exact ⟨hcard_le, fun c hc => ⟨hC3 c hc, parallel_fiber_le_four h5 s c⟩⟩

lemma four_block_unique_of_two_pts {U : Finset ℝ²} {F1 F2 : Finset ℝ²}
    {L1 L2 : AffineSubspace ℝ ℝ²}
    (hL1 : L1 ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hL2 : L2 ∈ linesWithPointsFor 4 (U : Set ℝ²))
    (hF1 : F1 = U.filter (fun q => q ∈ L1))
    (hF2 : F2 = U.filter (fun q => q ∈ L2))
    {a b : ℝ²} (hab : a ≠ b) (ha1 : a ∈ F1) (hb1 : b ∈ F1) (ha2 : a ∈ F2) (hb2 : b ∈ F2) :
    F1 = F2 := by
  have haL1 : a ∈ L1 := (Finset.mem_filter.mp (hF1 ▸ ha1)).2
  have hbL1 : b ∈ L1 := (Finset.mem_filter.mp (hF1 ▸ hb1)).2
  have haL2 : a ∈ L2 := (Finset.mem_filter.mp (hF2 ▸ ha2)).2
  have hbL2 : b ∈ L2 := (Finset.mem_filter.mp (hF2 ▸ hb2)).2
  have hLeq : L1 = L2 := (line_through hL1 haL1 hbL1 hab).symm.trans (line_through hL2 haL2 hbL2 hab)
  rw [hF1, hF2, hLeq]

lemma four_web_card_le_prod {U X Y : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hXY : Disjoint X Y)
    (hQL : ∀ F ∈ Q, ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L))
    (hFXY : ∀ F ∈ Q, (∃ x ∈ X, x ∈ F) ∧ (∃ y ∈ Y, y ∈ F)) :
    Q.card ≤ X.card * Y.card := by
  choose fx hfxX hfxF using fun F hF => (hFXY F hF).1
  choose fy hfyY hfyF using fun F hF => (hFXY F hF).2
  let φ : Finset ℝ² → ℝ² × ℝ² := fun F =>
    if h : F ∈ Q then (fx F h, fy F h) else (0, 0)
  have hmaps : ∀ F ∈ Q, φ F ∈ X ×ˢ Y := by
    intro F hF
    dsimp [φ]; rw [dif_pos hF]
    exact Finset.mem_product.mpr ⟨hfxX F hF, hfyY F hF⟩
  have hinj : Set.InjOn φ (Q : Set (Finset ℝ²)) := by
    intro F1 hF1 F2 hF2 heq
    have h1 : F1 ∈ Q := hF1
    have h2 : F2 ∈ Q := hF2
    dsimp [φ] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    have hx_eq : fx F1 h1 = fx F2 h2 := congrArg Prod.fst heq
    have hy_eq : fy F1 h1 = fy F2 h2 := congrArg Prod.snd heq
    have hne : fx F1 h1 ≠ fy F1 h1 :=
      fun h => Finset.disjoint_left.mp hXY (hfxX F1 h1) (h ▸ hfyY F1 h1)
    obtain ⟨L1, hL1, hF1eq⟩ := hQL F1 h1
    obtain ⟨L2, hL2, hF2eq⟩ := hQL F2 h2
    exact four_block_unique_of_two_pts hL1 hL2 hF1eq hF2eq hne
      (hfxF F1 h1) (hfyF F1 h1) (hx_eq ▸ hfxF F2 h2) (hy_eq ▸ hfyF F2 h2)
  simpa [Finset.card_product] using Finset.card_le_card_of_injOn φ hmaps hinj

lemma four_block_pair_packing {U W : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hQW : ∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L)) :
    12 * Q.card ≤ W.card * (W.card - 1) := by
  let pairsOf : Finset ℝ² → Finset (ℝ² × ℝ²) := fun F => F.offDiag
  have hdisj : (Q : Set (Finset ℝ²)).PairwiseDisjoint pairsOf := by
    intro F1 hF1 F2 hF2 hne
    refine Finset.disjoint_left.mpr fun ab hab1 hab2 => ?_
    obtain ⟨ha1, hb1, hab_ne⟩ := Finset.mem_offDiag.mp hab1
    obtain ⟨ha2, hb2, _⟩ := Finset.mem_offDiag.mp hab2
    obtain ⟨L1, hL1, hF1eq⟩ := (hQW F1 hF1).2.2
    obtain ⟨L2, hL2, hF2eq⟩ := (hQW F2 hF2).2.2
    exact hne (four_block_unique_of_two_pts hL1 hL2 hF1eq hF2eq hab_ne ha1 hb1 ha2 hb2)
  have hcard12 : ∀ F ∈ Q, (pairsOf F).card = 12 := by
    intro F hF
    dsimp [pairsOf]
    rw [Finset.offDiag_card, (hQW F hF).2.1]
  have hsub : Q.biUnion pairsOf ⊆ W.offDiag := by
    intro ab hab
    obtain ⟨F, hF, habF⟩ := Finset.mem_biUnion.mp hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp habF
    exact Finset.mem_offDiag.mpr ⟨(hQW F hF).1 ha, (hQW F hF).1 hb, hne⟩
  calc
    12 * Q.card = ∑ F ∈ Q, (pairsOf F).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Q.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.offDiag.card := Finset.card_le_card hsub
    _ = W.card * W.card - W.card := W.offDiag_card
    _ = W.card * (W.card - 1) := (Nat.mul_sub_one W.card W.card).symm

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

/-- Any nonzero polynomial `P ∈ ℝ[X, Y]` of total degree `≤ 3` vanishes at all 4 points of `F`
for at most `3` four-point blocks `F ∈ Q`. -/
lemma four_block_le_three_of_deg_le_three {U : Finset ℝ²} {Q : Finset (Finset ℝ²)}
    (hQ : ∀ F ∈ Q, F.card = 4 ∧
      ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L))
    {P : MvPolynomial (Fin 2) ℝ} (hP : P ≠ 0) (hd : P.totalDegree ≤ 3) :
    (Q.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 := by
  let QF := Q.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)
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
  have hpairs : ∀ F ∈ QF, ∃ uv : ℝ² × ℝ², uv.1 ∈ F ∧ uv.2 ∈ F ∧ uv.1 ≠ uv.2 := by
    intro F hF
    have h1lt : 1 < F.card := by rw [(hQ F (Finset.mem_filter.mp hF).1).1]; decide
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
    exact ⟨(u, v), hu, hv, huv⟩
  choose uv huv1 huv2 huv_ne using hpairs
  let uOf : Finset ℝ² → ℝ² := fun F => if h : F ∈ QF then (uv F h).1 else 0
  let vOf : Finset ℝ² → ℝ² := fun F => if h : F ∈ QF then (uv F h).2 else EuclideanSpace.single 0 1
  let n0 : Finset ℝ² → ℝ := fun F => -((vOf F) 1 - (uOf F) 1)
  let n1 : Finset ℝ² → ℝ := fun F => (vOf F) 0 - (uOf F) 0
  let c0 : Finset ℝ² → ℝ := fun F => n0 F * (uOf F) 0 + n1 F * (uOf F) 1
  let r : Finset ℝ² → ℝ := fun F => c0 F - (n0 F * p0 0 + n1 F * p0 1)
  have huv_mem : ∀ F (hF : F ∈ QF), uOf F ∈ F ∧ vOf F ∈ F ∧ uOf F ≠ vOf F := by
    intro F hF
    dsimp [uOf, vOf]; rw [dif_pos hF, dif_pos hF]
    exact ⟨huv1 F hF, huv2 F hF, huv_ne F hF⟩
  have hline_van : ∀ F ∈ QF, ∀ x : ℝ², n0 F * x 0 + n1 F * x 1 = c0 F →
      MvPolynomial.eval (fun i => x i) P = 0 := by
    intro F hF x hx
    obtain ⟨hFQ, hFvan⟩ := Finset.mem_filter.mp hF
    obtain ⟨hF4, L, hL4, hFeq⟩ := hQ F hFQ
    obtain ⟨hu, hv, huv⟩ := huv_mem F hF
    have hFL : ∀ p ∈ F, p ∈ L := by
      intro p hp
      have hp' : p ∈ U.filter (fun q => q ∈ L) := by rw [← hFeq]; exact hp
      exact (Finset.mem_filter.mp hp').2
    have hLeq : line[ℝ, uOf F, vOf F] = L := line_through hL4 (hFL _ hu) (hFL _ hv) huv
    have hdet : (-((vOf F) 1 - (uOf F) 1)) * (x 0 - (uOf F) 0) +
        ((vOf F) 0 - (uOf F) 0) * (x 1 - (uOf F) 1) = 0 := by
      dsimp [n0, n1, c0] at hx; linarith
    exact vanish_on_affine_line hF4 hFL hu hv huv hLeq hd hFvan x hdet
  have hr_nz : ∀ F ∈ QF, r F ≠ 0 := by
    intro F hF hr0
    have hon : n0 F * p0 0 + n1 F * p0 1 = c0 F := by dsimp [r] at hr0; linarith
    exact hp0P (hline_van F hF p0 hon)
  have hnorm_pos : ∀ F ∈ QF, 0 < (n0 F) ^ 2 + (n1 F) ^ 2 := by
    intro F hF
    obtain ⟨_, _, huv⟩ := huv_mem F hF
    have hd_pos := sq_norm_pos_r2 huv
    dsimp [n0, n1]; linarith
  let bad1 : Finset ℝ := QF.image (fun F => -n0 F / n1 F)
  let bad2 : Finset ℝ := (QF ×ˢ QF).image (fun FF =>
    (r FF.2 * n0 FF.1 - r FF.1 * n0 FF.2) / (r FF.1 * n1 FF.2 - r FF.2 * n1 FF.1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad1 ∪ bad2)
  have hs1 : s ∉ bad1 := fun h => hs (Finset.mem_union_left _ h)
  have hs2 : s ∉ bad2 := fun h => hs (Finset.mem_union_right _ h)
  have hden_nz : ∀ F ∈ QF, n0 F + s * n1 F ≠ 0 := by
    intro F hF h0
    by_cases hn1_0 : n1 F = 0
    · rw [hn1_0, mul_zero, add_zero] at h0
      have hpos := hnorm_pos F hF
      rw [h0, hn1_0] at hpos; norm_num at hpos
    · apply hs1
      refine Finset.mem_image.mpr ⟨F, hF, ?_⟩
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
  let tval : Finset ℝ² → ℝ := fun F => r F / (n0 F + s * n1 F)
  have ht_inj : Set.InjOn tval (QF : Set (Finset ℝ²)) := by
    intro F1 hF1 F2 hF2 hxy
    have hF1m : F1 ∈ QF := hF1
    have hF2m : F2 ∈ QF := hF2
    have hd1 := hden_nz F1 hF1m
    have hd2 := hden_nz F2 hF2m
    have hcross : r F1 * (n0 F2 + s * n1 F2) = r F2 * (n0 F1 + s * n1 F1) :=
      (div_eq_div_iff hd1 hd2).mp hxy
    by_cases hcoef : r F1 * n1 F2 - r F2 * n1 F1 = 0
    · have hnum : r F2 * n0 F1 - r F1 * n0 F2 = 0 := by
        linear_combination -hcross + s * hcoef
      have hr1_nz : r F1 ≠ 0 := hr_nz F1 hF1m
      obtain ⟨hF1Q, _⟩ := Finset.mem_filter.mp hF1m
      obtain ⟨hF2Q, _⟩ := Finset.mem_filter.mp hF2m
      obtain ⟨_, L1, hL1, hF1eq⟩ := hQ F1 hF1Q
      obtain ⟨_, L2, hL2, hF2eq⟩ := hQ F2 hF2Q
      obtain ⟨hu1, hv1, huv1_ne⟩ := huv_mem F1 hF1m
      obtain ⟨hu2, hv2, huv2_ne⟩ := huv_mem F2 hF2m
      have hon_L2 : ∀ q : ℝ², n0 F1 * q 0 + n1 F1 * q 1 = c0 F1 → q ∈ L2 := by
        intro q hq
        have hid : r F1 * (n0 F2 * (q 0 - (uOf F2) 0) + n1 F2 * (q 1 - (uOf F2) 1)) = 0 := by
          have hq' : n0 F1 * q 0 + n1 F1 * q 1 - c0 F1 = 0 := by linarith
          dsimp only [r, c0] at hcoef hnum hq' ⊢
          linear_combination -(q 0 - p0 0) * hnum + (q 1 - p0 1) * hcoef +
            (n0 F2 * (uOf F2) 0 + n1 F2 * (uOf F2) 1 -
             (n0 F2 * p0 0 + n1 F2 * p0 1)) * hq'
        have hdet := (mul_eq_zero.mp hid).resolve_left hr1_nz
        have hd2_pos : 0 < ((vOf F2) 0 - (uOf F2) 0) ^ 2 + ((vOf F2) 1 - (uOf F2) 1) ^ 2 :=
          sq_norm_pos_r2 huv2_ne
        have hd2_nz := hd2_pos.ne'
        let tq : ℝ := ((q 0 - (uOf F2) 0) * ((vOf F2) 0 - (uOf F2) 0) +
            (q 1 - (uOf F2) 1) * ((vOf F2) 1 - (uOf F2) 1)) /
            (((vOf F2) 0 - (uOf F2) 0) ^ 2 + ((vOf F2) 1 - (uOf F2) 1) ^ 2)
        have hq_lm : AffineMap.lineMap (uOf F2) (vOf F2) tq = q := by
          apply r2_ext
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination ((vOf F2) 1 - (uOf F2) 1) * hdet
          · rw [lineMap_coord]
            dsimp [tq]; dsimp [n0, n1] at hdet
            field_simp [hd2_nz]
            linear_combination -((vOf F2) 0 - (uOf F2) 0) * hdet
        have hq_pair : q ∈ line[ℝ, uOf F2, vOf F2] :=
          mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tq, hq_lm⟩
        have hu2_flt : uOf F2 ∈ U.filter (fun p => p ∈ L2) := by rw [← hF2eq]; exact hu2
        have hv2_flt : vOf F2 ∈ U.filter (fun p => p ∈ L2) := by rw [← hF2eq]; exact hv2
        have hL2_eq := line_through hL2
          (Finset.mem_filter.mp hu2_flt).2
          (Finset.mem_filter.mp hv2_flt).2 huv2_ne
        exact hL2_eq ▸ hq_pair
      have hu1_on : n0 F1 * (uOf F1) 0 + n1 F1 * (uOf F1) 1 = c0 F1 := rfl
      have hv1_on : n0 F1 * (vOf F1) 0 + n1 F1 * (vOf F1) 1 = c0 F1 := by
        dsimp [n0, n1, c0]; ring
      have hu1_flt : uOf F1 ∈ U.filter (fun p => p ∈ L1) := by rw [← hF1eq]; exact hu1
      have hv1_flt : vOf F1 ∈ U.filter (fun p => p ∈ L1) := by rw [← hF1eq]; exact hv1
      have hu1_F2 : uOf F1 ∈ F2 := by
        rw [hF2eq]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu1_flt).1, hon_L2 _ hu1_on⟩
      have hv1_F2 : vOf F1 ∈ F2 := by
        rw [hF2eq]
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv1_flt).1, hon_L2 _ hv1_on⟩
      exact four_block_unique_of_two_pts hL1 hL2 hF1eq hF2eq huv1_ne hu1 hv1 hu1_F2 hv1_F2
    · exfalso
      apply hs2
      refine Finset.mem_image.mpr ⟨(F1, F2), Finset.mem_product.mpr ⟨hF1m, hF2m⟩, ?_⟩
      field_simp [hcoef]; linear_combination -hcross
  let R : Finset ℝ := QF.image tval
  have hR_card : R.card = QF.card := Finset.card_image_of_injOn ht_inj
  have hR_sub : R.val ⊆ h.roots := by
    intro t ht
    obtain ⟨F, hFQF, rfl⟩ := Finset.mem_image.mp ht
    rw [Polynomial.mem_roots hh_nz, Polynomial.IsRoot, eval_line_poly]
    have hon : n0 F * (p0 + tval F • dir) 0 + n1 F * (p0 + tval F • dir) 1 = c0 F := by
      have hden := hden_nz F hFQF
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hdir0, hdir1, tval, r]
      have hmul : (c0 F - (n0 F * p0 0 + n1 F * p0 1)) / (n0 F + s * n1 F) * (n0 F + s * n1 F) =
          c0 F - (n0 F * p0 0 + n1 F * p0 1) := div_mul_cancel₀ _ hden
      linear_combination hmul
    exact hline_van F hFQF _ hon
  have hle : R.card ≤ h.natDegree := by
    simpa using Polynomial.card_le_degree_of_subset_roots hR_sub
  have hdeg : h.natDegree ≤ 3 := (natDegree_line_poly_le P p0 dir).trans hd
  change QF.card ≤ 3
  omega

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7.H2 := by
  intro h1 h2 η hη
  by_cases hη_le : η ≤ 1 / 3
  · obtain ⟨ρ, hρ, hreg⟩ := h1 η hη
    obtain ⟨N1, hsparse⟩ := h2 η ρ hη hη_le hρ
    obtain ⟨K, hK⟩ := exists_nat_gt ((N1 : ℝ) / ρ)
    refine ⟨max K 1, fun U hUcard hU5 m hm hC_ex => ?_⟩
    by_contra! hdense
    choose C hC_lb hC_3 using hC_ex
    let Lfin : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite U).toFinset
    have hLfin_card : Lfin.card = (linesWithPointsFor 4 (U : Set ℝ²)).ncard := by
      rw [← Set.ncard_coe_finset]
      congr 1
      exact (four_lines_finite U).coe_toFinset
    let blockOf : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => U.filter (fun q => q ∈ L)
    have hblock_inj : Set.InjOn blockOf (Lfin : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      have hL1_m := (four_lines_finite U).mem_toFinset.mp hL1
      have hL2_m := (four_lines_finite U).mem_toFinset.mp hL2
      have h1lt : 1 < (blockOf L1).card := by rw [four_points hL1_m]; decide
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1lt
      have ha1 : a ∈ L1 := (Finset.mem_filter.mp ha).2
      have hb1 : b ∈ L1 := (Finset.mem_filter.mp hb).2
      have ha2 : a ∈ L2 := (Finset.mem_filter.mp (heq ▸ ha)).2
      have hb2 : b ∈ L2 := (Finset.mem_filter.mp (heq ▸ hb)).2
      exact (line_through hL1_m ha1 hb1 hab).symm.trans (line_through hL2_m ha2 hb2 hab)
    let Q : Finset (Finset ℝ²) := Lfin.image blockOf
    have hQ_card : Q.card = (linesWithPointsFor 4 (U : Set ℝ²)).ncard :=
      (Finset.card_image_of_injOn hblock_inj).trans hLfin_card
    have hQ4 : ∀ F ∈ Q, F ⊆ U ∧ F.card = 4 := by
      intro F hF
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp hF
      exact ⟨Finset.filter_subset _ U, four_points ((four_lines_finite U).mem_toFinset.mp hL)⟩
    have hQ_dense : η * (U.card : ℝ) ^ 2 ≤ Q.card := by rw [hQ_card]; exact hdense
    obtain ⟨U0, U1, U2, U3, Q', h0U, h1U, h2U, h3U, hQ'Q,
      hd01, hd02, hd03, hd12, hd13, hd23, hQ'dense, hQ'rb, hQ'deg⟩ := hreg U Q hQ4 hQ_dense
    let W := U0 ∪ U1 ∪ U2 ∪ U3
    have hWU : W ⊆ U := by
      intro p hp
      simp only [W, Finset.mem_union] at hp
      rcases hp with ((h | h) | h) | h
      · exact h0U h
      · exact h1U h
      · exact h2U h
      · exact h3U h
    have hQ'L : ∀ F ∈ Q', ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L) := by
      intro F hF
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp (hQ'Q hF)
      exact ⟨L, (four_lines_finite U).mem_toFinset.mp hL, rfl⟩
    have hK_le : K ≤ U.card := (le_max_left K 1).trans hUcard
    have hUpos : (0 : ℝ) < (U.card : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right K 1).trans hUcard))
    have hpart_ex : ∀ {X F : Finset ℝ²}, (F ∩ X).card = 1 → ∃ x ∈ X, x ∈ F := by
      intro X F hc1
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
      have hxm : x ∈ F ∩ X := by rw [hx]; exact Finset.mem_singleton_self x
      exact ⟨x, (Finset.mem_inter.mp hxm).2, (Finset.mem_inter.mp hxm).1⟩
    have hpart_lb : ∀ {X Y : Finset ℝ²}, Disjoint X Y → Y ⊆ U →
        (∀ F ∈ Q', (F ∩ X).card = 1 ∧ (F ∩ Y).card = 1) →
        ρ * (U.card : ℝ) ≤ X.card := by
      intro X Y hXY hYU hXYF
      have hprod : Q'.card ≤ X.card * Y.card :=
        four_web_card_le_prod hXY hQ'L (fun F hF => ⟨hpart_ex (hXYF F hF).1, hpart_ex (hXYF F hF).2⟩)
      have hprod2 : Q'.card ≤ X.card * U.card :=
        hprod.trans (Nat.mul_le_mul_left X.card (Finset.card_le_card hYU))
      have hreal : (Q'.card : ℝ) ≤ (X.card : ℝ) * (U.card : ℝ) := by exact_mod_cast hprod2
      have hmul : (ρ * (U.card : ℝ)) * (U.card : ℝ) ≤ (X.card : ℝ) * (U.card : ℝ) := by
        have hsq : (ρ * (U.card : ℝ)) * (U.card : ℝ) = ρ * (U.card : ℝ) ^ 2 := by ring
        rw [hsq]; exact hQ'dense.trans hreal
      exact le_of_mul_le_mul_right hmul hUpos
    have hU0_lb : ρ * (U.card : ℝ) ≤ U0.card :=
      hpart_lb hd01 h1U fun F hF => ⟨(hQ'rb F hF).2.1, (hQ'rb F hF).2.2.1⟩
    have hU1_lb : ρ * (U.card : ℝ) ≤ U1.card :=
      hpart_lb hd01.symm h0U fun F hF => ⟨(hQ'rb F hF).2.2.1, (hQ'rb F hF).2.1⟩
    have hU2_lb : ρ * (U.card : ℝ) ≤ U2.card :=
      hpart_lb hd02.symm h0U fun F hF => ⟨(hQ'rb F hF).2.2.2.1, (hQ'rb F hF).2.1⟩
    have hU3_lb : ρ * (U.card : ℝ) ≤ U3.card :=
      hpart_lb hd03.symm h0U fun F hF => ⟨(hQ'rb F hF).2.2.2.2, (hQ'rb F hF).2.1⟩
    have hN1_le_W : N1 ≤ W.card := by
      have h0W : U0 ⊆ W := by intro x hx; simp [W, hx]
      have hW_lb : ρ * (U.card : ℝ) ≤ W.card :=
        hU0_lb.trans (by exact_mod_cast Finset.card_le_card h0W)
      have hlt : (N1 : ℝ) < (K : ℝ) * ρ := (div_lt_iff₀ hρ).mp hK
      have hKU : (K : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hK_le
      have hNW : (N1 : ℝ) ≤ (W.card : ℝ) :=
        le_trans hlt.le (le_trans (mul_le_mul_of_nonneg_right hKU hρ.le)
          (by rw [mul_comm]; exact hW_lb))
      exact_mod_cast hNW
    have hC_pinch : ∀ k : Fin 4, η * (U.card : ℝ) ≤ (C k).card ∧ 3 * (C k).card ≤ U.card ∧
        ∀ c ∈ C k, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c)).card ∧
          (U.filter (fun q => q 1 = m k * q 0 + c)).card ≤ 4 := by
      intro k
      obtain ⟨h3C, hpinch⟩ := parallel_pencil_pinch hU5 (m k) (hC_3 k)
      exact ⟨hC_lb k, h3C, hpinch⟩
    have hpack : 12 * Q'.card ≤ W.card * (W.card - 1) :=
      four_block_pair_packing fun F hF => ⟨(hQ'rb F hF).1, (hQ4 F (hQ'Q hF)).2, hQ'L F hF⟩
    have hQ'_full : ∀ F ∈ Q', F ⊆ W ∧ F.card = 4 ∧
        (F ∩ U0).card = 1 ∧ (F ∩ U1).card = 1 ∧ (F ∩ U2).card = 1 ∧ (F ∩ U3).card = 1 ∧
        ∃ L ∈ linesWithPointsFor 4 (U : Set ℝ²), F = U.filter (fun q => q ∈ L) :=
      fun F hF => ⟨(hQ'rb F hF).1, (hQ4 F (hQ'Q hF)).2,
        (hQ'rb F hF).2.1, (hQ'rb F hF).2.2.1, (hQ'rb F hF).2.2.2.1, (hQ'rb F hF).2.2.2.2,
        hQ'L F hF⟩
    have hcubic : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (Q'.filter (fun F => ∀ p ∈ F, MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
      fun P hP0 hPdeg =>
        four_block_le_three_of_deg_le_three (fun F hF => ⟨(hQ4 F (hQ'Q hF)).2, hQ'L F hF⟩) hP0 hPdeg
    have hlt := hsparse U U0 U1 U2 U3 Q' hN1_le_W hWU hU5
      hd01 hd02 hd03 hd12 hd13 hd23 m C hm hC_pinch hpack
      hU0_lb hU1_lb hU2_lb hU3_lb hQ'_full hQ'deg hcubic
    linarith
  · push Not at hη_le
    refine ⟨1, fun U hUcard hU5 m _ hC_ex => ?_⟩
    obtain ⟨C0, hC0_lb, hC0_3⟩ := hC_ex 0
    obtain ⟨h3C0, _⟩ := parallel_pencil_pinch hU5 (m 0) hC0_3
    have h3R : (3 : ℝ) * (C0.card : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast h3C0
    have hUpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUcard
    exfalso
    nlinarith

end OMA.R_Erdos101_erdos_101_R7_H2_R4
