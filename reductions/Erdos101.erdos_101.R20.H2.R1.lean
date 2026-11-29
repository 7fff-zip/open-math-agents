import OMAReductions.R_Erdos101_erdos_101_R20

-- Reduction Erdos101.erdos_101.R20.H2.R1 of step Erdos101.erdos_101.R20.H2

/-!
# Global Quadratic Subspace Threshold (`D ≥ 6`), `η < 1 / 3` Star Cutoff, and Cubic Exclusion (`R20.H2.R1`)

Target `OMA.R_Erdos101_erdos_101_R20.H2` asks to rule out arbitrarily large five-free point sets
`T ⊆ ℝ²` of minimum four-point-line degree `≥ η |T|` whose line-wise quadratic space `K₂(T)` has
dimension at most `D`.

We prove unconditionally:
1. **Star 3-point packing and `1 / 3 ≤ η` elimination (`star_three_packing`)**: around any `p ∈ T`,
   distinct four-point lines through `p` carve out pairwise disjoint `3`-point subsets of
   `T.erase p`, yielding `3 * A.card ≤ T.card - 1`. This settles `R20.H2` unconditionally whenever
   `1 / 3 ≤ η`.
2. **Global quadratic subspace lower bound (`dim K₂(T) ≥ 6`) and `D < 6` elimination**: via `H1`,
   the six global quadratic monomials `{1, x, y, x², x y, y²}` belong to `K₂(T)` and remain linearly
   independent on any `T` supporting at least `3` four-point lines (`N ≥ ⌈3 / η⌉₊ + 1`), settling
   `R20.H2` unconditionally whenever `D < 6`.
3. **Full four-point-line hypergraph conservation and cubic curve exclusion (`B = toFinset(...)`)**:
   in the remaining regime `0 < η < 1 / 3` and `6 ≤ D`, the finite family `B` of all four-point
   lines of `T` satisfies `∑_{p ∈ T} deg_B(p) = 4 * B.card`, `(η / 4) * |T|² ≤ B.card`,
   `12 * B.card ≤ T.card * (T.card - 1)`, and real algebraic cubic curve exclusion
   (`deg P ≤ 3 → ≤ 3` lines of `B`).

This splits `R20.H2` into:
- `H1`: existence and linear independence of `6` line-wise quadratic functions `F₀ : Fin 6 → ℝ² → ℝ`
  on any configuration `T` carrying at least `3` four-point lines (proved via the `6` global
  quadratic monomials and Bézout conic exclusion `deg P ≤ 2 → ≤ 2` lines).
- `H2`: boundedness in the non-trivial regime `0 < η < 1 / 3` and `6 ≤ D`, equipped with the full
  finite four-point-line family `B`, quadratic lower bound `(η / 4) |T|² ≤ |B|`, Steiner pair
  packing `12 |B| ≤ |T|(|T| - 1)`, `dim K₂(T) ≥ 6` witness `F₀`, and cubic curve exclusion.
-/

namespace OMA.R_Erdos101_erdos_101_R20_H2_R1

open EuclideanGeometry
open scoped Classical Finset

/-- Six global line-wise quadratic functions that are linearly independent on every point set `T`
supporting at least `3` four-point lines (`dim K₂(T) ≥ 6`). -/
def H1 : Prop :=
  ∃ F₀ : Fin 6 → ℝ² → ℝ,
    (∀ (T : Finset ℝ²) (j : Fin 6) (L : AffineSubspace ℝ ℝ²),
      L ∈ linesWithPointsFor 4 (T : Set ℝ²) →
      ∃ Q : MvPolynomial (Fin 2) ℝ,
        Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F₀ j p = MvPolynomial.eval (fun i => p i) Q) ∧
    ∀ (T : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),
      3 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      ∀ a : Fin 6 → ℝ, (∀ p ∈ T, ∑ j : Fin 6, a j * F₀ j p = 0) → a = 0

/-- Core: boundedness of `K₂(T)`-constrained minimum-degree five-free configurations in the
strictly open regime `0 < η < 1 / 3` and `6 ≤ D`, equipped with explicit four-point-line hypergraph
bounds, `6`-dimensional quadratic independence, and degree-`≤ 3` algebraic curve exclusion. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 3 → ∀ D : ℝ, 6 ≤ D → ∃ N : ℕ,
    ∀ (T : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
      N ≤ T.card →
      NonCollinearFor 5 (T : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
      (η / 4) * (T.card : ℝ) ^ 2 ≤ (B.card : ℝ) →
      12 * B.card ≤ T.card * (T.card - 1) →
      (∀ p ∈ T, η * (T.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) ∧
        3 * (B.filter (fun L => p ∈ L)).card ≤ T.card - 1) →
      (∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
        (B.filter (fun L => ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3) →
      ¬ (∀ (m : ℕ) (F : Fin m → ℝ² → ℝ),
        (∀ j, ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²), ∃ Q : MvPolynomial (Fin 2) ℝ,
          Q.totalDegree ≤ 2 ∧ ∀ p ∈ T, p ∈ L → F j p = MvPolynomial.eval (fun i => p i) Q) →
        D < m →
        ∃ a : Fin m → ℝ, a ≠ 0 ∧ ∀ p ∈ T, ∑ j, a j * F j p = 0)

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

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

/-- Star 3-point packing: four-point lines of `T` passing through `p ∈ T` cut pairwise disjoint
`3`-point subsets out of `T.erase p`, giving `3 * A.card ≤ T.card - 1`. -/
lemma star_three_packing {T : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)} {p : ℝ²}
    (hpT : p ∈ T)
    (hA : ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    3 * A.card ≤ T.card - 1 := by
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (T.filter (fun q => q ∈ L)).erase p
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqp, hqL1_f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hqL2_f⟩ := Finset.mem_erase.mp hq2
    have hqL1 : q ∈ L1 := (Finset.mem_filter.mp hqL1_f).2
    have hqL2 : q ∈ L2 := (Finset.mem_filter.mp hqL2_f).2
    have e1 := line_through (hA L1 hL1).2 (hA L1 hL1).1 hqL1 hqp.symm
    have e2 := line_through (hA L2 hL2).2 (hA L2 hL2).1 hqL2 hqp.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have hp_mem : p ∈ T.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hpT, (hA L hL).1⟩
    have hc4 := four_points (hA L hL).2
    have h1 := Finset.card_erase_add_one hp_mem
    dsimp [fib]; omega
  have hsub : A.biUnion fib ⊆ T.erase p := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqp, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqp, (Finset.mem_filter.mp hqf).1⟩
  have hT_er : (T.erase p).card = T.card - 1 := Finset.card_erase_of_mem hpT
  calc
    3 * A.card = ∑ L ∈ A, (fib L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (T.erase p).card := Finset.card_le_card hsub
    _ = T.card - 1 := hT_er

lemma double_count_four_lines {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (∑ p ∈ T, (B.filter (fun L => p ∈ L)).card) = 4 * B.card := by
  have hb := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := T) (t := B) (r := fun p L => p ∈ L)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at hb
  have h4 : ∀ L ∈ B, (T.filter (fun p => p ∈ L)).card = 4 :=
    fun L hL => four_points (hB L hL)
  calc
    (∑ p ∈ T, (B.filter (fun L => p ∈ L)).card)
        = ∑ L ∈ B, (T.filter (fun p => p ∈ L)).card := by convert hb
    _ = ∑ _L ∈ B, 4 := Finset.sum_congr rfl h4
    _ = 4 * B.card := by simp [mul_comm]

lemma four_lines_pair_packing {T : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    12 * B.card ≤ T.card * (T.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (T.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL
    dsimp [pairsOf]
    rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairsOf ⊆ T.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * B.card = ∑ L ∈ B, (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ T.offDiag.card := Finset.card_le_card hsub
    _ = T.card * T.card - T.card := T.offDiag_card
    _ = T.card * (T.card - 1) := (Nat.mul_sub_one T.card T.card).symm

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

/-- Bézout line exclusion up to degree `d ≤ 3`: any nonzero bivariate polynomial `P ∈ ℝ[X, Y]` of
`totalDegree ≤ d` (`d ≤ 3`) vanishes at all four `T`-points of at most `d` four-point lines in `B`. -/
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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R20.H2 := by
  rintro ⟨F₀, hF₀_mem, hF₀_ind⟩ h2 η hη D
  by_cases hη_ge : 1 / 3 ≤ η
  · refine ⟨1, fun T hN _ hdeg _ => ?_⟩
    obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    obtain ⟨A, hA_lb, hA_inc⟩ := hdeg p0 hp0
    have hstar := star_three_packing hp0 hA_inc
    have hstar_r : (3 : ℝ) * (A.card : ℝ) ≤ (T.card : ℝ) - 1 := by
      have h1 : 1 ≤ T.card := hN
      exact_mod_cast hstar
    have hT_pos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hN
    have h13 : (1 / 3 : ℝ) * (T.card : ℝ) ≤ η * (T.card : ℝ) :=
      mul_le_mul_of_nonneg_right hη_ge hT_pos.le
    linarith
  · push Not at hη_ge
    by_cases hD_lt : D < 6
    · refine ⟨max 1 (⌈(3 : ℝ) / η⌉₊ + 1), fun T hN _ hdeg hdep => ?_⟩
      have hT1 : 1 ≤ T.card := (le_max_left _ _).trans hN
      have hT_ceil : ⌈(3 : ℝ) / η⌉₊ + 1 ≤ T.card := (le_max_right _ _).trans hN
      obtain ⟨p0, hp0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨A, hA_lb, hA_inc⟩ := hdeg p0 hp0
      have h3_le_etaT : (3 : ℝ) ≤ η * (T.card : ℝ) := by
        have hc : (3 : ℝ) / η ≤ (⌈(3 : ℝ) / η⌉₊ : ℝ) := Nat.le_ceil _
        have hlt : (⌈(3 : ℝ) / η⌉₊ : ℝ) < (T.card : ℝ) := by exact_mod_cast hT_ceil
        have hdiv : (3 : ℝ) / η ≤ (T.card : ℝ) := hc.trans hlt.le
        have hmul := (div_le_iff₀ hη).mp hdiv
        linarith
      have hA3 : 3 ≤ A.card := by
        have hr : (3 : ℝ) ≤ (A.card : ℝ) := h3_le_etaT.trans hA_lb
        exact_mod_cast hr
      obtain ⟨a, ha_nz, ha_sum⟩ := hdep 6 F₀ (fun j L hL => hF₀_mem T j L hL)
        (by exact_mod_cast hD_lt)
      exact ha_nz (hF₀_ind T A hA3 (fun L hL => (hA_inc L hL).2) a ha_sum)
    · push Not at hD_lt
      obtain ⟨N0, hsparse⟩ := h2 η hη hη_ge D hD_lt
      refine ⟨N0, fun T hN h5 hdeg => ?_⟩
      let B : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite T).toFinset
      have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
        fun L => Set.Finite.mem_toFinset _
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
        fun L hL => (hB_iff L).mp hL
      have hT_B_deg : ∀ p ∈ T, η * (T.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) ∧
          3 * (B.filter (fun L => p ∈ L)).card ≤ T.card - 1 := by
        intro p hp
        obtain ⟨A, hA_lb, hA_inc⟩ := hdeg p hp
        have hsub : A ⊆ B.filter (fun L => p ∈ L) := by
          intro L hL
          exact Finset.mem_filter.mpr ⟨(hB_iff L).mpr (hA_inc L hL).2, (hA_inc L hL).1⟩
        have hle : (A.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have hstar := star_three_packing hp
          (fun L hL => ⟨(Finset.mem_filter.mp hL).2, hB_mem L (Finset.mem_filter.mp hL).1⟩)
        exact ⟨hA_lb.trans hle, hstar⟩
      have hB_quad : (η / 4) * (T.card : ℝ) ^ 2 ≤ (B.card : ℝ) := by
        have hdc := double_count_four_lines hB_mem
        have hdc_r : (∑ p ∈ T, ((B.filter (fun L => p ∈ L)).card : ℝ)) = 4 * (B.card : ℝ) := by
          exact_mod_cast hdc
        have hsum_ge : (T.card : ℝ) * (η * (T.card : ℝ)) ≤
            ∑ p ∈ T, ((B.filter (fun L => p ∈ L)).card : ℝ) := by
          calc
            (T.card : ℝ) * (η * (T.card : ℝ)) = ∑ _p ∈ T, (η * (T.card : ℝ)) := by simp
            _ ≤ ∑ p ∈ T, ((B.filter (fun L => p ∈ L)).card : ℝ) :=
              Finset.sum_le_sum fun p hp => (hT_B_deg p hp).1
        nlinarith
      have hB_pack : 12 * B.card ≤ T.card * (T.card - 1) := four_lines_pair_packing hB_mem
      have hB_cub : ∀ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 → P.totalDegree ≤ 3 →
          (B.filter (fun L => ∀ p ∈ T, p ∈ L → MvPolynomial.eval (fun i => p i) P = 0)).card ≤ 3 :=
        fun P hP hd => four_lines_le_deg_of_deg_le_three hB_mem hP le_rfl hd
      exact hsparse T B hN h5 hB_iff hB_quad hB_pack hT_B_deg hB_cub

end OMA.R_Erdos101_erdos_101_R20_H2_R1
