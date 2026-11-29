import OMAStatements.S_arxiv_2206_15277

/-!
Proof of Theorem 1.1 of Wang and Xue (arXiv:2206.15277):
Every bounded non-subsingleton set in four-dimensional l_p space (1 <= p <= top)
can be covered by 16 subsets of strictly smaller diameter.

Case split on p:
1. p = top and 2 < p < top: bisect the 4 coordinate bounding intervals into 16 sub-boxes;
   each sub-box has diameter at most (1/2) D (for p = top) or (4^(1/p) / 2) D < D (for p > 2).
2. 1 < p <= 2: pass to compact closure scaled to diameter 2, use the 4x4 Hadamard coordinates
   y = g^(-1) x, prove |y_i(x) - y_i(x')| <= ||x - x'||_p (with equality forcing x - x' along
   the i-th Hadamard axis via strict convexity of t^p) and ||x - x'||_p <= ||y(x) - y(x')||_2
   (via concavity of t^(p/2)); bisecting the 4 Hadamard coordinates gives 16 compact parts of
   diameter strictly less than 2.
3. p = 1: pass to compact closure scaled to diameter 2, center the 4 odd-sign Hadamard slabs
   |<u_i, x>| <= 1, cover {||x||_1 <= 9/8} by 8 l_1-balls of radius 7/8 around +-(1/4) e_k,
   and cover the remaining points by 4 cap sets {sigma_i <u_i, x> >= 9/8}, each of diameter <= 7/4.
-/

namespace OMA.S_arxiv_2206_15277

namespace Proof

open Finset BigOperators

private abbrev E (p : ENNReal) := FourDimensionalLp p

private noncomputable def equivBits : Fin 16 ≃ (Fin 4 → Bool) :=
  (Fintype.equivFinOfCardEq (by decide : Fintype.card (Fin 4 → Bool) = 16)).symm

private lemma diam_pos_of_not_subsingleton {p : ENNReal} [Fact (1 ≤ p)]
    {X : Set (E p)} (hb : Bornology.IsBounded X) (hns : ¬ X.Subsingleton) :
    0 < Metric.diam X := by
  have hex : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := by
    by_contra h
    push Not at h
    exact hns fun x hx y hy => h x hx y hy
  rcases hex with ⟨x, hx, y, hy, hne⟩
  exact lt_of_lt_of_le (dist_pos.mpr hne) (Metric.dist_le_diam_of_mem hb hx hy)

private lemma isCompact_closure_of_isBounded {p : ENNReal} [Fact (1 ≤ p)]
    {X : Set (E p)} (hb : Bornology.IsBounded X) : IsCompact (closure X) := by
  rcases (Metric.isBounded_iff_subset_closedBall (0 : E p)).mp hb with ⟨R, hR⟩
  exact (isCompact_closedBall (0 : E p) R).of_isClosed_subset isClosed_closure
    (closure_minimal hR Metric.isClosed_closedBall)

private lemma diam_image_affine {p : ENNReal} [Fact (1 ≤ p)]
    {s : Set (E p)} (hs : Bornology.IsBounded s) {c : ℝ} (hc : 0 < c) (t : E p) :
    Metric.diam ((fun x : E p => c • x + t) '' s) = c * Metric.diam s := by
  let φ : E p → E p := fun x => c • x + t
  have hdist : ∀ x y : E p, dist (φ x) (φ y) = c * dist x y := by
    intro x y
    simp only [φ, dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
  have hle : Metric.diam (φ '' s) ≤ c * Metric.diam s := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg hc.le Metric.diam_nonneg) ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hdist]
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem hs hx hy) hc.le
  have hge : c * Metric.diam s ≤ Metric.diam (φ '' s) := by
    have hbdd : Bornology.IsBounded (φ '' s) := by
      rw [Metric.isBounded_iff_subset_closedBall (φ 0)]
      rcases (Metric.isBounded_iff_subset_closedBall (0 : E p)).mp hs with ⟨R, hR⟩
      refine ⟨c * R, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall, hdist]
      have hx' : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
      exact mul_le_mul_of_nonneg_left hx' hc.le
    have hs_le : Metric.diam s ≤ c⁻¹ * Metric.diam (φ '' s) := by
      refine Metric.diam_le_of_forall_dist_le (mul_nonneg (inv_nonneg.mpr hc.le) Metric.diam_nonneg) ?_
      intro x hx y hy
      have h1 : c * dist x y ≤ Metric.diam (φ '' s) := by
        rw [← hdist]
        exact Metric.dist_le_diam_of_mem hbdd ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
    have hmul := mul_le_mul_of_nonneg_left hs_le hc.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hmul
  exact le_antisymm hle hge

private lemma pull_back_partition {p : ENNReal} [Fact (1 ≤ p)]
    {K : Set (E p)} (hK : Bornology.IsBounded K) {c : ℝ} (hc : 0 < c) (t : E p)
    (hpart : ∃ parts : Fin 16 → Set (E p),
      (⋃ i, parts i) = (fun x : E p => c • x + t) '' K ∧
      ∀ i, Metric.diam (parts i) < Metric.diam ((fun x : E p => c • x + t) '' K)) :
    ∃ parts : Fin 16 → Set (E p), (⋃ i, parts i) = K ∧ ∀ i, Metric.diam (parts i) < Metric.diam K := by
  let φ : E p → E p := fun x => c • x + t
  let ψ : E p → E p := fun y => c⁻¹ • (y - t)
  have hψφ : ∀ x : E p, ψ (φ x) = x := by
    intro x
    simp [φ, ψ, inv_smul_smul₀ hc.ne']
  have hφψ : ∀ y : E p, φ (ψ y) = y := by
    intro y
    simp [φ, ψ, smul_inv_smul₀ hc.ne']
  have hψ_eq : ∀ y : E p, ψ y = c⁻¹ • y + (-(c⁻¹ • t)) := by
    intro y
    simp [ψ, sub_eq_add_neg]
  rcases hpart with ⟨parts, hunion, hdiam⟩
  refine ⟨fun i => ψ '' parts i, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, y, hy, rfl⟩
      have hy' : y ∈ φ '' K := by
        rw [← hunion]
        exact Set.mem_iUnion.mpr ⟨i, hy⟩
      rcases hy' with ⟨z, hz, rfl⟩
      rwa [hψφ]
    · intro hx
      have hφx : φ x ∈ ⋃ i, parts i := by
        rw [hunion]
        exact ⟨x, hx, rfl⟩
      rcases Set.mem_iUnion.mp hφx with ⟨i, hi⟩
      exact ⟨i, φ x, hi, hψφ x⟩
  · intro i
    have hbdd_im : Bornology.IsBounded (φ '' K) := by
      rw [Metric.isBounded_iff_subset_closedBall (φ 0)]
      rcases (Metric.isBounded_iff_subset_closedBall (0 : E p)).mp hK with ⟨R, hR⟩
      refine ⟨c * R, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [Metric.mem_closedBall]
      simp only [φ, dist_add_right, dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp (hR hx)) hc.le
    have hsub : parts i ⊆ φ '' K := by
      rw [← hunion]
      exact Set.subset_iUnion parts i
    have hbdd_i : Bornology.IsBounded (parts i) := hbdd_im.subset hsub
    have hdi : Metric.diam (ψ '' parts i) = c⁻¹ * Metric.diam (parts i) := by
      have hfun : ψ = fun y : E p => c⁻¹ • y + (-(c⁻¹ • t)) := funext hψ_eq
      rw [hfun]
      exact diam_image_affine hbdd_i (inv_pos.mpr hc) (-(c⁻¹ • t))
    rw [hdi]
    have hlt := hdiam i
    rw [diam_image_affine hK hc t] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hc)
    rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hmul

private lemma reduce_to_compact {p : ENNReal} [Fact (1 ≤ p)]
    {X : Set (E p)} (hb : Bornology.IsBounded X)
    (hpart : ∃ parts : Fin 16 → Set (E p),
      (⋃ i, parts i) = closure X ∧ ∀ i, Metric.diam (parts i) < Metric.diam (closure X)) :
    ∃ parts : Fin 16 → Set (E p),
      (⋃ i, parts i) = X ∧ ∀ i, Metric.diam (parts i) < Metric.diam X := by
  rcases hpart with ⟨parts, hunion, hdiam⟩
  have hbdd_cl : Bornology.IsBounded (closure X) := (isCompact_closure_of_isBounded hb).isBounded
  refine ⟨fun i => parts i ∩ X, ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, _, hx⟩; exact hx
    · intro hx
      have hcl : x ∈ ⋃ i, parts i := by rw [hunion]; exact subset_closure hx
      rcases Set.mem_iUnion.mp hcl with ⟨i, hi⟩
      exact ⟨i, hi, hx⟩
  · intro i
    have hsub : parts i ⊆ closure X := by rw [← hunion]; exact Set.subset_iUnion parts i
    have h1 : Metric.diam (parts i ∩ X) ≤ Metric.diam (parts i) :=
      Metric.diam_mono Set.inter_subset_left (hbdd_cl.subset hsub)
    have h2 : Metric.diam (parts i) < Metric.diam X := by
      simpa [Metric.diam_closure] using hdiam i
    exact lt_of_le_of_lt h1 h2

/-! ### Cases 1 and 2: p = top and 2 < p < top (coordinate box bisection) -/

private lemma case_gt_two {p : ENNReal} [Fact (1 ≤ p)] (hp : (2 : ENNReal) < p)
    {K : Set (E p)} (hKc : IsCompact K) (hKne : K.Nonempty) (hDpos : 0 < Metric.diam K) :
    ∃ parts : Fin 16 → Set (E p), (⋃ i, parts i) = K ∧ ∀ i, Metric.diam (parts i) < Metric.diam K := by
  set D := Metric.diam K
  have hKb : Bornology.IsBounded K := hKc.isBounded
  have hex_max : ∀ j : Fin 4, ∃ a ∈ K, IsMaxOn (fun x : E p => x.ofLp j) K a := fun j =>
    hKc.exists_isMaxOn hKne (PiLp.continuous_apply p (fun _ : Fin 4 => ℝ) j).continuousOn
  have hex_min : ∀ j : Fin 4, ∃ b ∈ K, IsMinOn (fun x : E p => x.ofLp j) K b := fun j =>
    hKc.exists_isMinOn hKne (PiLp.continuous_apply p (fun _ : Fin 4 => ℝ) j).continuousOn
  choose a ha hmax using hex_max
  choose b hb hmin using hex_min
  let M : Fin 4 → ℝ := fun j => (a j).ofLp j
  let m : Fin 4 → ℝ := fun j => (b j).ofLp j
  let c : Fin 4 → ℝ := fun j => (m j + M j) / 2
  have hwidth : ∀ j : Fin 4, M j - m j ≤ D := by
    intro j
    have h1 : M j - m j ≤ |(a j - b j).ofLp j| := by
      change (a j).ofLp j - (b j).ofLp j ≤ |(a j).ofLp j - (b j).ofLp j|
      exact le_abs_self _
    have h2 : |(a j - b j).ofLp j| ≤ ‖a j - b j‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a j - b j) j
    have h3 : ‖a j - b j‖ ≤ D := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hKb (ha j) (hb j)
    linarith
  let Q : (Fin 4 → Bool) → Set (E p) := fun s =>
    {x ∈ K | ∀ j : Fin 4, if s j then c j ≤ x.ofLp j else x.ofLp j ≤ c j}
  have hQ_coord : ∀ s x y, x ∈ Q s → y ∈ Q s → ∀ j : Fin 4, |x.ofLp j - y.ofLp j| ≤ D / 2 := by
    intro s x y hx hy j
    have hxj := hx.2 j
    have hyj := hy.2 j
    have hxlo : m j ≤ x.ofLp j := hmin j hx.1
    have hxhi : x.ofLp j ≤ M j := hmax j hx.1
    have hylo : m j ≤ y.ofLp j := hmin j hy.1
    have hyhi : y.ofLp j ≤ M j := hmax j hy.1
    have hw := hwidth j
    cases hsj : s j <;> simp only [hsj, Bool.false_eq_true, ↓reduceIte] at hxj hyj <;>
      dsimp only [c] at hxj hyj
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  refine ⟨fun i => Q (equivBits i), ?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩; exact hi.1
    · intro hx
      let s : Fin 4 → Bool := fun j => decide (c j ≤ x.ofLp j)
      refine ⟨equivBits.symm s, ?_⟩
      rw [Equiv.apply_symm_apply]
      refine ⟨hx, fun j => ?_⟩
      by_cases hcj : c j ≤ x.ofLp j
      · simp [s, hcj]
      · simp [s, hcj]; linarith
  · intro i
    set s := equivBits i
    by_cases htop : p = ⊤
    · subst htop
      have hle : Metric.diam (Q s) ≤ D / 2 := by
        refine Metric.diam_le_of_forall_dist_le (by linarith) fun x hx y hy => ?_
        rw [dist_eq_norm, PiLp.norm_eq_ciSup]
        refine ciSup_le fun j => ?_
        simpa [Real.norm_eq_abs] using hQ_coord s x y hx hy j
      linarith
    · set r := p.toReal
      have hr2 : 2 < r := by
        have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
        have hlt := ENNReal.toReal_strict_mono htop hp
        simpa [r] using hlt
      have hr0 : 0 < r := by linarith
      have hle : Metric.diam (Q s) ≤ (4 : ℝ) ^ (1 / r) * (D / 2) := by
        refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
        rw [PiLp.dist_eq_sum hr0]
        have hsum : (∑ j : Fin 4, dist (x.ofLp j) (y.ofLp j) ^ r) ≤
            4 * (D / 2) ^ r := by
          calc (∑ j : Fin 4, dist (x.ofLp j) (y.ofLp j) ^ r)
              ≤ ∑ _j : Fin 4, (D / 2) ^ r := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [Real.dist_eq]
                exact Real.rpow_le_rpow (abs_nonneg _) (hQ_coord s x y hx hy j) hr0.le
            _ = 4 * (D / 2) ^ r := by simp
        calc (∑ j : Fin 4, dist (x.ofLp j) (y.ofLp j) ^ r) ^ (1 / r)
            ≤ (4 * (D / 2) ^ r) ^ (1 / r) :=
              Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg dist_nonneg _)
                hsum (by positivity)
          _ = (4 : ℝ) ^ (1 / r) * ((D / 2) ^ r) ^ (1 / r) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = (4 : ℝ) ^ (1 / r) * (D / 2) := by
              rw [← Real.rpow_mul (by linarith), mul_one_div_cancel hr0.ne', Real.rpow_one]
      have h4lt : (4 : ℝ) ^ (1 / r) < 2 := by
        have hexp : 1 / r < (1 : ℝ) / 2 := by
          rw [one_div_lt_one_div hr0 (by norm_num : (0 : ℝ) < 2)]
          exact hr2
        have hlt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) hexp
        have h4half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
          rw [← Real.sqrt_eq_rpow]; norm_num
        rwa [h4half] at hlt
      have hstrict : (4 : ℝ) ^ (1 / r) * (D / 2) < 2 * (D / 2) :=
        mul_lt_mul_of_pos_right h4lt (by linarith)
      linarith

/-! ### Shared 4x4 Hadamard matrix H_4 -/

private def hMat (i k : Fin 4) : ℝ :=
  if (i = 0 ∧ k = 3) ∨ (i = 1 ∧ k = 0) ∨ (i = 2 ∧ k = 1) ∨ (i = 3 ∧ k = 2) then -1 else 1

private lemma hMat_abs (i k : Fin 4) : |hMat i k| = 1 := by
  fin_cases i <;> fin_cases k <;> simp [hMat]

private lemma hMat_sq (i k : Fin 4) : hMat i k ^ 2 = 1 := by
  fin_cases i <;> fin_cases k <;> simp [hMat]

private lemma hMat_row_orth (i j : Fin 4) :
    (∑ k : Fin 4, hMat i k * hMat j k) = if i = j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [hMat, Fin.sum_univ_four] <;> norm_num

private lemma hMat_col_orth (k l : Fin 4) :
    (∑ i : Fin 4, hMat i k * hMat i l) = if k = l then 4 else 0 := by
  fin_cases k <;> fin_cases l <;> simp [hMat, Fin.sum_univ_four] <;> norm_num

/-! ### Case 3: 1 < p <= 2 (Hadamard cube and strict convexity) -/

private noncomputable def yCoord {p : ENNReal} (r : ℝ) (x : E p) (i : Fin 4) : ℝ :=
  (4 : ℝ) ^ (1 / r - 1) * ∑ k : Fin 4, hMat i k * x.ofLp k

private lemma yCoord_sub {p : ENNReal} (r : ℝ) (x x' : E p) (i : Fin 4) :
    yCoord r (x - x') i = yCoord r x i - yCoord r x' i := by
  simp only [yCoord, ← mul_sub, ← Finset.sum_sub_distrib]
  rfl

private lemma continuous_yCoord {p : ENNReal} (r : ℝ) (i : Fin 4) :
    Continuous (fun x : E p => yCoord r x i) := by
  unfold yCoord
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
  exact continuous_const.mul (PiLp.continuous_apply p (fun _ : Fin 4 => ℝ) k)

private lemma ofLp_eq_yCoord {p : ENNReal} {r : ℝ} (x : E p) (k : Fin 4) :
    x.ofLp k = (4 : ℝ) ^ (-(1 / r)) * ∑ i : Fin 4, hMat i k * yCoord r x i := by
  have hsum : (∑ i : Fin 4, hMat i k * yCoord r x i) =
      (4 : ℝ) ^ (1 / r - 1) * (4 * x.ofLp k) := by
    simp only [yCoord]
    calc (∑ i : Fin 4, hMat i k * ((4 : ℝ) ^ (1 / r - 1) * ∑ l : Fin 4, hMat i l * x.ofLp l))
        = (4 : ℝ) ^ (1 / r - 1) * ∑ i : Fin 4, ∑ l : Fin 4, (hMat i k * hMat i l) * x.ofLp l := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun l _ => by ring
      _ = (4 : ℝ) ^ (1 / r - 1) * ∑ l : Fin 4, (∑ i : Fin 4, hMat i k * hMat i l) * x.ofLp l := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
      _ = (4 : ℝ) ^ (1 / r - 1) * (4 * x.ofLp k) := by
            congr 1
            simp only [hMat_col_orth]
            rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hlk; simp [Ne.symm hlk]
            · intro h; exact absurd (Finset.mem_univ k) h
  rw [hsum]
  have h4 : (4 : ℝ) ^ (-(1 / r)) * (4 : ℝ) ^ (1 / r - 1) * 4 = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    have hexp : -(1 / r) + (1 / r - 1) = -1 := by ring
    rw [hexp, Real.rpow_neg_one]
    norm_num
  calc x.ofLp k = 1 * x.ofLp k := (one_mul _).symm
    _ = ((4 : ℝ) ^ (-(1 / r)) * (4 : ℝ) ^ (1 / r - 1) * 4) * x.ofLp k := by rw [h4]
    _ = (4 : ℝ) ^ (-(1 / r)) * ((4 : ℝ) ^ (1 / r - 1) * (4 * x.ofLp k)) := by ring

private lemma abs_yCoord_le_norm {p : ENNReal} [Fact (1 ≤ p)]
    (hr1 : 1 < p.toReal) (x : E p) (i : Fin 4) :
    |yCoord p.toReal x i| ≤ ‖x‖ := by
  set r := p.toReal
  have hr0 : 0 < r := by linarith
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hsum_le : |∑ k : Fin 4, hMat i k * x.ofLp k| ≤ ∑ k : Fin 4, |x.ofLp k| := by
    calc |∑ k : Fin 4, hMat i k * x.ofLp k|
        ≤ ∑ k : Fin 4, |hMat i k * x.ofLp k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin 4, |x.ofLp k| := by
          refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, hMat_abs, one_mul]
  have hconv := (convexOn_rpow hr1.le).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin 4 => (1 / 4 : ℝ)) (p := fun k : Fin 4 => |x.ofLp k|)
    (fun _ _ => by norm_num) (by simp) (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  have hnorm_r : ∑ k : Fin 4, |x.ofLp k| ^ r = ‖x‖ ^ r := by
    rw [PiLp.norm_eq_sum hr0, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.norm_eq_abs]
  rw [hnorm_r] at hconv
  have hpow : |yCoord r x i| ^ r ≤ ‖x‖ ^ r := by
    have habs_y : |yCoord r x i| ≤ (4 : ℝ) ^ (1 / r) * ((1 / 4 : ℝ) * ∑ k : Fin 4, |x.ofLp k|) := by
      unfold yCoord
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h4pos _)]
      have h4eq : (4 : ℝ) ^ (1 / r - 1) = (4 : ℝ) ^ (1 / r) * (1 / 4 : ℝ) := by
        rw [Real.rpow_sub h4pos, Real.rpow_one, div_eq_mul_inv]; ring
      rw [h4eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (by positivity)
    calc |yCoord r x i| ^ r
        ≤ ((4 : ℝ) ^ (1 / r) * ((1 / 4 : ℝ) * ∑ k : Fin 4, |x.ofLp k|)) ^ r :=
          Real.rpow_le_rpow (abs_nonneg _) habs_y hr0.le
      _ = ((4 : ℝ) ^ (1 / r)) ^ r * ((1 / 4 : ℝ) * ∑ k : Fin 4, |x.ofLp k|) ^ r :=
          Real.mul_rpow (by positivity) (by positivity)
      _ = 4 * ((1 / 4 : ℝ) * ∑ k : Fin 4, |x.ofLp k|) ^ r := by
          rw [← Real.rpow_mul h4pos.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
      _ ≤ 4 * ((1 / 4 : ℝ) * ‖x‖ ^ r) := mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = ‖x‖ ^ r := by ring
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / r)
  rwa [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (norm_nonneg _),
    mul_one_div_cancel hr0.ne', Real.rpow_one, Real.rpow_one] at h1

private lemma yCoord_eq_two_implies_orth_zero {p : ENNReal} [Fact (1 ≤ p)]
    (hr1 : 1 < p.toReal) {x : E p} {i : Fin 4}
    (hxnorm : ‖x‖ ≤ 2) (hy : |yCoord p.toReal x i| = 2) :
    ∀ j : Fin 4, j ≠ i → yCoord p.toReal x j = 0 := by
  set r := p.toReal
  have hr0 : 0 < r := by linarith
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hcase : ∀ z : E p, ‖z‖ ≤ 2 → yCoord r z i = 2 → ∀ j : Fin 4, j ≠ i → yCoord r z j = 0 := by
    intro z hzn hzy j hji
    let d : Fin 4 → ℝ := fun k => hMat i k * z.ofLp k
    have hsum_d : (1 / 4 : ℝ) * ∑ k : Fin 4, d k = 2 * (4 : ℝ) ^ (-(1 / r)) := by
      have h1 : (4 : ℝ) ^ (1 / r - 1) * ∑ k : Fin 4, d k = 2 := hzy
      have h4eq : (4 : ℝ) ^ (1 / r - 1) = (4 : ℝ) ^ (1 / r) * (1 / 4 : ℝ) := by
        rw [Real.rpow_sub h4pos, Real.rpow_one, div_eq_mul_inv]; ring
      rw [h4eq, mul_assoc] at h1
      have hmul := congrArg (fun t => (4 : ℝ) ^ (-(1 / r)) * t) h1
      rw [← mul_assoc, ← Real.rpow_add h4pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
      linarith
    have hle1 : (1 / 4 : ℝ) * ∑ k : Fin 4, d k ≤ (1 / 4 : ℝ) * ∑ k : Fin 4, |d k| := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact Finset.sum_le_sum fun k _ => le_abs_self _
    have hnorm_z : ∑ k : Fin 4, |d k| ^ r = ‖z‖ ^ r := by
      rw [PiLp.norm_eq_sum hr0,
        ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
        one_div_mul_cancel hr0.ne', Real.rpow_one]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [d]
      rw [abs_mul, hMat_abs, one_mul, Real.norm_eq_abs]
    have hconv := (convexOn_rpow hr1.le).map_sum_le (t := Finset.univ)
      (w := fun _ : Fin 4 => (1 / 4 : ℝ)) (p := fun k : Fin 4 => |d k|)
      (fun _ _ => by norm_num) (by simp) (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
    have hval_lhs : ((1 / 4 : ℝ) * ∑ k : Fin 4, d k) ^ r = (1 / 4 : ℝ) * (2 : ℝ) ^ r := by
      rw [hsum_d, Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul h4pos.le]
      have hexp : -(1 / r) * r = -1 := by field_simp
      rw [hexp, Real.rpow_neg_one]; ring
    have hrhs_le : (1 / 4 : ℝ) * ∑ k : Fin 4, |d k| ^ r ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ r := by
      rw [hnorm_z]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hzn hr0.le) (by norm_num)
    have hpow_le : ((1 / 4 : ℝ) * ∑ k : Fin 4, d k) ^ r ≤ ((1 / 4 : ℝ) * ∑ k : Fin 4, |d k|) ^ r :=
      Real.rpow_le_rpow (by rw [hsum_d]; positivity) hle1 hr0.le
    have hpow_eq : ((1 / 4 : ℝ) * ∑ k : Fin 4, d k) ^ r = ((1 / 4 : ℝ) * ∑ k : Fin 4, |d k|) ^ r :=
      le_antisymm hpow_le (hconv.trans (hrhs_le.trans hval_lhs.ge))
    have hconv_eq : ((1 / 4 : ℝ) * ∑ k : Fin 4, |d k|) ^ r = (1 / 4 : ℝ) * ∑ k : Fin 4, |d k| ^ r :=
      le_antisymm hconv (hrhs_le.trans (hval_lhs.symm.trans hpow_eq).le)
    have hsum_eq : ∑ k : Fin 4, d k = ∑ k : Fin 4, |d k| := by
      have h1 := congrArg (fun t : ℝ => t ^ (1 / r)) hpow_eq
      rw [← Real.rpow_mul (by rw [hsum_d]; positivity),
        ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hr0.ne', Real.rpow_one, Real.rpow_one] at h1
      linarith
    have hd_nonneg : ∀ k : Fin 4, d k = |d k| := by
      have hiff := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := d) (g := fun k => |d k|) (fun k _ => le_abs_self _)).mp hsum_eq
      intro k; exact hiff k (Finset.mem_univ k)
    have hd_const : ∀ k : Fin 4, |d k| = |d 0| := by
      intro k
      by_contra hne
      have hlt := (strictConvexOn_rpow hr1).map_sum_lt (t := Finset.univ)
        (w := fun _ : Fin 4 => (1 / 4 : ℝ)) (p := fun l : Fin 4 => |d l|)
        (fun _ _ => by norm_num) (by simp) (fun _ _ => Set.mem_Ici.mpr (abs_nonneg _))
        ⟨k, Finset.mem_univ k, 0, Finset.mem_univ 0, hne⟩
      simp only [smul_eq_mul, ← Finset.mul_sum] at hlt
      linarith
    have hz_eq : ∀ k : Fin 4, z.ofLp k = hMat i k * d 0 := by
      intro k
      have hdk : d k = d 0 := by rw [hd_nonneg k, hd_const k, ← hd_nonneg 0]
      have hmul := congrArg (fun t => hMat i k * t) hdk
      dsimp only [d] at hmul
      rw [← mul_assoc, ← sq, hMat_sq, one_mul] at hmul
      exact hmul
    unfold yCoord
    have hzero : (∑ k : Fin 4, hMat j k * z.ofLp k) = 0 := by
      calc (∑ k : Fin 4, hMat j k * z.ofLp k)
          = ∑ k : Fin 4, (hMat j k * hMat i k) * d 0 := by
              refine Finset.sum_congr rfl fun k _ => by rw [hz_eq k]; ring
        _ = (∑ k : Fin 4, hMat j k * hMat i k) * d 0 := (Finset.sum_mul _ _ _).symm
        _ = 0 := by rw [hMat_row_orth, if_neg hji, zero_mul]
    rw [hzero, mul_zero]
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp hy with hpos | hneg
  · exact hcase x hxnorm hpos
  · intro j hji
    have hyneg : yCoord r (-x) i = 2 := by
      have hsub := yCoord_sub r 0 x i
      have hy0 : yCoord r (0 : E p) i = 0 := by simp [yCoord]
      rw [zero_sub, hy0, zero_sub] at hsub
      linarith
    have h0 := hcase (-x) (by rwa [norm_neg]) hyneg j hji
    have hsub := yCoord_sub r 0 x j
    have hy0 : yCoord r (0 : E p) j = 0 := by simp [yCoord]
    rw [zero_sub, hy0, zero_sub] at hsub
    linarith

private lemma norm_le_l2_yCoord {p : ENNReal} [Fact (1 ≤ p)]
    (hr0 : 0 < p.toReal) (hr2 : p.toReal ≤ 2) (x : E p) :
    ‖x‖ ≤ Real.sqrt (∑ i : Fin 4, yCoord p.toReal x i ^ 2) := by
  set r := p.toReal
  have h4pos : (0 : ℝ) < 4 := by norm_num
  set S : ℝ := ∑ i : Fin 4, yCoord r x i ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hparseval : ∑ k : Fin 4, x.ofLp k ^ 2 = (4 : ℝ) ^ (1 - 2 / r) * S := by
    have h1 : ∀ k : Fin 4, x.ofLp k ^ 2 =
        (4 : ℝ) ^ (-(2 / r)) * (∑ i : Fin 4, hMat i k * yCoord r x i) ^ 2 := by
      intro k
      rw [ofLp_eq_yCoord (r := r) x k, mul_pow, ← Real.rpow_natCast ((4 : ℝ) ^ (-(1 / r))) 2,
        ← Real.rpow_mul h4pos.le]
      congr 2; push_cast; ring
    simp_rw [h1, ← Finset.mul_sum]
    have hsq : ∑ k : Fin 4, (∑ i : Fin 4, hMat i k * yCoord r x i) ^ 2 = 4 * S := by
      calc ∑ k : Fin 4, (∑ i : Fin 4, hMat i k * yCoord r x i) ^ 2
          = ∑ k : Fin 4, ∑ i : Fin 4, ∑ j : Fin 4,
              (hMat i k * hMat j k) * (yCoord r x i * yCoord r x j) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin 4, ∑ j : Fin 4,
              (∑ k : Fin 4, hMat i k * hMat j k) * (yCoord r x i * yCoord r x j) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = ∑ i : Fin 4, 4 * yCoord r x i ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp_rw [hMat_row_orth]
              rw [Finset.sum_eq_single i]
              · simp [sq]
              · intro j _ hji; simp [Ne.symm hji]
              · intro h; exact absurd (Finset.mem_univ i) h
        _ = 4 * S := by rw [← Finset.mul_sum]
    rw [hsq, ← mul_assoc]
    congr 1
    conv_rhs => rw [show (1 - 2 / r : ℝ) = -(2 / r) + 1 by ring]
    rw [Real.rpow_add h4pos, Real.rpow_one]
  have hconc := (Real.concaveOn_rpow (by positivity : 0 ≤ r / 2)
    (by linarith : r / 2 ≤ 1)).le_map_sum (t := Finset.univ)
    (w := fun _ : Fin 4 => (1 / 4 : ℝ)) (p := fun k : Fin 4 => x.ofLp k ^ 2)
    (fun _ _ => by norm_num) (by simp) (fun _ _ => Set.mem_Ici.mpr (sq_nonneg _))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconc
  have hlhs : ∑ k : Fin 4, (x.ofLp k ^ 2) ^ (r / 2) = ‖x‖ ^ r := by
    rw [PiLp.norm_eq_sum hr0,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sq_abs (x.ofLp k), ← Real.rpow_natCast |x.ofLp k| 2,
      ← Real.rpow_mul (abs_nonneg _), Real.norm_eq_abs]
    have hexp : ((2 : ℕ) : ℝ) * (r / 2) = p.toReal := by push_cast; dsimp only [r]; ring
    rw [hexp]
  have hrhs : ((1 / 4 : ℝ) * ∑ k : Fin 4, x.ofLp k ^ 2) ^ (r / 2) =
      (1 / 4 : ℝ) * S ^ (r / 2) := by
    rw [hparseval]
    have h4eq : (1 / 4 : ℝ) * (4 : ℝ) ^ (1 - 2 / r) = (4 : ℝ) ^ (-(2 / r)) := by
      rw [show (1 - 2 / r : ℝ) = 1 + (-(2 / r)) by ring, Real.rpow_add h4pos, Real.rpow_one]
      ring
    rw [← mul_assoc, h4eq, Real.mul_rpow (by positivity) hS0, ← Real.rpow_mul h4pos.le]
    have hexp : -(2 / r) * (r / 2) = -1 := by field_simp
    rw [hexp, Real.rpow_neg_one, one_div]
  rw [hlhs, hrhs] at hconc
  have hpow : ‖x‖ ^ r ≤ S ^ (r / 2) := by linarith
  have h1 := Real.rpow_le_rpow (by positivity) hpow (by positivity : (0 : ℝ) ≤ 1 / r)
  rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul hS0,
    mul_one_div_cancel hr0.ne', Real.rpow_one] at h1
  have hexp2 : r / 2 * (1 / r) = 1 / 2 := by field_simp
  rw [hexp2, ← Real.sqrt_eq_rpow] at h1
  exact h1

private lemma diam_quadrant_lt_two_of_full_cube {p : ENNReal} [Fact (1 ≤ p)]
    (hr1 : 1 < p.toReal) (hr2 : p.toReal ≤ 2)
    {K' : Set (E p)} (hK'c : IsCompact K') (hK'D : Metric.diam K' = 2)
    (hyK' : ∀ x ∈ K', ∀ i : Fin 4, -1 ≤ yCoord p.toReal x i ∧ yCoord p.toReal x i ≤ 1)
    (ha' : ∀ i : Fin 4, ∃ u ∈ K', yCoord p.toReal u i = 1)
    (hb' : ∀ i : Fin 4, ∃ v ∈ K', yCoord p.toReal v i = -1)
    (s : Fin 4 → Bool) :
    Metric.diam {x ∈ K' | ∀ i : Fin 4,
      if s i then 0 ≤ yCoord p.toReal x i else yCoord p.toReal x i ≤ 0} < 2 := by
  set r := p.toReal
  have hr0 : 0 < r := by linarith
  have hK'b : Bornology.IsBounded K' := hK'c.isBounded
  let Qs : Set (E p) := {x ∈ K' | ∀ i : Fin 4,
    if s i then 0 ≤ yCoord r x i else yCoord r x i ≤ 0}
  change Metric.diam Qs < 2
  have hno2 : ∀ x ∈ K', ∀ i j : Fin 4, i ≠ j →
      ¬ (|yCoord r x i| = 1 ∧ |yCoord r x j| = 1) := by
    intro x hx i j hij ⟨hxi, hxj⟩
    have hex_v : ∃ v ∈ K', yCoord r v i = -yCoord r x i := by
      rcases abs_eq zero_le_one |>.mp hxi with h1 | hm1
      · rcases hb' i with ⟨v, hv, hvi⟩; exact ⟨v, hv, by linarith⟩
      · rcases ha' i with ⟨v, hv, hvi⟩; exact ⟨v, hv, by linarith⟩
    rcases hex_v with ⟨v, hv, hvi⟩
    have hxv_y : |yCoord r (x - v) i| = 2 := by
      rw [yCoord_sub, hvi, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos, hxi]
      norm_num
    have hxv_norm : ‖x - v‖ ≤ 2 := by
      rw [← dist_eq_norm, ← hK'D]
      exact Metric.dist_le_diam_of_mem hK'b hx hv
    have hvj : yCoord r v j = yCoord r x j := by
      have h0 := yCoord_eq_two_implies_orth_zero hr1 hxv_norm hxv_y j hij.symm
      rw [yCoord_sub] at h0; linarith
    have hex_z : ∃ z ∈ K', yCoord r z j = -yCoord r x j := by
      rcases abs_eq zero_le_one |>.mp hxj with h1 | hm1
      · rcases hb' j with ⟨z, hz, hzj⟩; exact ⟨z, hz, by linarith⟩
      · rcases ha' j with ⟨z, hz, hzj⟩; exact ⟨z, hz, by linarith⟩
    rcases hex_z with ⟨z, hz, hzj⟩
    have hxz_y : |yCoord r (x - z) j| = 2 := by
      rw [yCoord_sub, hzj, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos, hxj]
      norm_num
    have hxz_norm : ‖x - z‖ ≤ 2 := by
      rw [← dist_eq_norm, ← hK'D]
      exact Metric.dist_le_diam_of_mem hK'b hx hz
    have hzi1 : yCoord r z i = yCoord r x i := by
      have h0 := yCoord_eq_two_implies_orth_zero hr1 hxz_norm hxz_y i hij
      rw [yCoord_sub] at h0; linarith
    have hvz_y : |yCoord r (v - z) j| = 2 := by
      rw [yCoord_sub, hvj, hzj, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos two_pos, hxj]
      norm_num
    have hvz_norm : ‖v - z‖ ≤ 2 := by
      rw [← dist_eq_norm, ← hK'D]
      exact Metric.dist_le_diam_of_mem hK'b hv hz
    have hzi2 : yCoord r z i = -yCoord r x i := by
      have h0 := yCoord_eq_two_implies_orth_zero hr1 hvz_norm hvz_y i hij
      rw [yCoord_sub, hvi] at h0; linarith
    have hx0 : yCoord r x i = 0 := by linarith
    rw [hx0, abs_zero] at hxi; norm_num at hxi
  by_cases hne : Qs.Nonempty
  · have hQc : IsCompact Qs := by
      have hcl : IsClosed {x : E p | ∀ i : Fin 4,
          if s i then 0 ≤ yCoord r x i else yCoord r x i ≤ 0} := by
        have heq : {x : E p | ∀ i : Fin 4,
            if s i then 0 ≤ yCoord r x i else yCoord r x i ≤ 0} =
            ⋂ i : Fin 4, {x : E p | if s i then 0 ≤ yCoord r x i else yCoord r x i ≤ 0} := by
          ext x; simp
        rw [heq]
        refine isClosed_iInter fun i => ?_
        cases hsi : s i <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact isClosed_le (continuous_yCoord r i) continuous_const
        · exact isClosed_le continuous_const (continuous_yCoord r i)
      exact hK'c.inter_right hcl
    have hprod_c : IsCompact (Qs ×ˢ Qs) := hQc.prod hQc
    have hprod_ne : (Qs ×ˢ Qs).Nonempty := hne.prod hne
    obtain ⟨⟨x, x'⟩, ⟨hx, hx'⟩, hmax_d⟩ :=
      hprod_c.exists_isMaxOn hprod_ne continuous_dist.continuousOn
    have hdiam_le : Metric.diam Qs ≤ dist x x' := by
      refine Metric.diam_le_of_forall_dist_le dist_nonneg fun u hu v hv => ?_
      exact isMaxOn_iff.mp hmax_d (u, v) ⟨hu, hv⟩
    suffices hlt_pair : dist x x' < 2 from lt_of_le_of_lt hdiam_le hlt_pair
    by_contra hge
    push Not at hge
    have hdist_le_l2 : dist x x' ≤ Real.sqrt (∑ i : Fin 4, yCoord r (x - x') i ^ 2) := by
      rw [dist_eq_norm]; exact norm_le_l2_yCoord hr0 hr2 (x - x')
    have hdiff : ∀ i : Fin 4, |yCoord r (x - x') i| ≤ 1 := by
      intro i
      rw [yCoord_sub]
      have hx1 := hyK' x hx.1 i
      have hx2 := hyK' x' hx'.1 i
      have hs1 := hx.2 i
      have hs2 := hx'.2 i
      cases hsi : s i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    have hsq_le : ∀ i : Fin 4, yCoord r (x - x') i ^ 2 ≤ 1 := by
      intro i
      rw [← sq_abs]
      nlinarith [hdiff i, abs_nonneg (yCoord r (x - x') i)]
    have hsum_le4 : (∑ i : Fin 4, yCoord r (x - x') i ^ 2) ≤ 4 := by
      calc (∑ i : Fin 4, yCoord r (x - x') i ^ 2)
          ≤ ∑ _i : Fin 4, (1 : ℝ) := Finset.sum_le_sum fun i _ => hsq_le i
        _ = 4 := by norm_num
    have hsum_ge4 : 4 ≤ ∑ i : Fin 4, yCoord r (x - x') i ^ 2 := by
      have hsqrt : 2 ≤ Real.sqrt (∑ i : Fin 4, yCoord r (x - x') i ^ 2) := hge.trans hdist_le_l2
      have hsq4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hsqrt 2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq4
      linarith
    have hsum_eq4 : (∑ i : Fin 4, yCoord r (x - x') i ^ 2) = ∑ _i : Fin 4, (1 : ℝ) := by
      have : (∑ _i : Fin 4, (1 : ℝ)) = 4 := by norm_num
      linarith
    have hsq_eq1 : ∀ i : Fin 4, yCoord r (x - x') i ^ 2 = 1 := by
      have hiff := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun i => yCoord r (x - x') i ^ 2) (g := fun _ => (1 : ℝ))
        (fun i _ => hsq_le i)).mp hsum_eq4
      intro i; exact hiff i (Finset.mem_univ i)
    have hunit_or : ∀ i : Fin 4, |yCoord r x i| = 1 ∨ |yCoord r x' i| = 1 := by
      intro i
      have habs1 : |yCoord r x i - yCoord r x' i| = 1 := by
        have h1 := hsq_eq1 i
        rw [yCoord_sub, ← sq_abs] at h1
        nlinarith [abs_nonneg (yCoord r x i - yCoord r x' i)]
      have hx1 := hyK' x hx.1 i
      have hx2 := hyK' x' hx'.1 i
      have hs1 := hx.2 i
      have hs2 := hx'.2 i
      cases hsi : s i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      · rcases abs_eq zero_le_one |>.mp habs1 with hpos | hneg
        · right; rw [abs_of_nonpos hs2]; linarith
        · left; rw [abs_of_nonpos hs1]; linarith
      · rcases abs_eq zero_le_one |>.mp habs1 with hpos | hneg
        · left; rw [abs_of_nonneg hs1]; linarith
        · right; rw [abs_of_nonneg hs2]; linarith
    rcases hunit_or 0 with h0 | h0 <;>
    rcases hunit_or 1 with h1 | h1 <;>
    rcases hunit_or 2 with h2 | h2
    · exact hno2 x hx.1 0 1 (by decide) ⟨h0, h1⟩
    · exact hno2 x hx.1 0 1 (by decide) ⟨h0, h1⟩
    · exact hno2 x hx.1 0 2 (by decide) ⟨h0, h2⟩
    · exact hno2 x' hx'.1 1 2 (by decide) ⟨h1, h2⟩
    · exact hno2 x hx.1 1 2 (by decide) ⟨h1, h2⟩
    · exact hno2 x' hx'.1 0 2 (by decide) ⟨h0, h2⟩
    · exact hno2 x' hx'.1 0 1 (by decide) ⟨h0, h1⟩
    · exact hno2 x' hx'.1 0 1 (by decide) ⟨h0, h1⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Metric.diam_empty]
    norm_num

private lemma case_one_lt_le_two {p : ENNReal} [Fact (1 ≤ p)]
    (hp1 : (1 : ENNReal) < p) (hp2 : p ≤ 2)
    {K : Set (E p)} (hKc : IsCompact K) (hKne : K.Nonempty) (hD : Metric.diam K = 2) :
    ∃ parts : Fin 16 → Set (E p), (⋃ i, parts i) = K ∧ ∀ i, Metric.diam (parts i) < 2 := by
  have htop : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp2
  set r := p.toReal
  have hr1 : 1 < r := by
    have hlt := ENNReal.toReal_strict_mono htop hp1
    simpa [r] using hlt
  have hr2 : r ≤ 2 := by
    have hle := ENNReal.toReal_mono (by norm_num : (2 : ENNReal) ≠ ⊤) hp2
    simpa [r] using hle
  have hr0 : 0 < r := by linarith
  have hKb : Bornology.IsBounded K := hKc.isBounded
  have hex_max : ∀ i : Fin 4, ∃ a ∈ K, IsMaxOn (fun x : E p => yCoord r x i) K a := fun i =>
    hKc.exists_isMaxOn hKne (continuous_yCoord r i).continuousOn
  have hex_min : ∀ i : Fin 4, ∃ b ∈ K, IsMinOn (fun x : E p => yCoord r x i) K b := fun i =>
    hKc.exists_isMinOn hKne (continuous_yCoord r i).continuousOn
  choose a ha hmax using hex_max
  choose b hb hmin using hex_min
  let M : Fin 4 → ℝ := fun i => yCoord r (a i) i
  let m : Fin 4 → ℝ := fun i => yCoord r (b i) i
  let c : Fin 4 → ℝ := fun i => (m i + M i) / 2
  let w : Fin 4 → ℝ := fun i => (M i - m i) / 2
  let t : E p := WithLp.toLp p (fun k : Fin 4 => (4 : ℝ) ^ (-(1 / r)) * ∑ j : Fin 4, hMat j k * c j)
  have hyt : ∀ i : Fin 4, yCoord r t i = c i := by
    intro i
    unfold yCoord
    have hsum : (∑ k : Fin 4, hMat i k * t.ofLp k) =
        (4 : ℝ) ^ (-(1 / r)) * (4 * c i) := by
      simp only [t]
      calc (∑ k : Fin 4, hMat i k * ((4 : ℝ) ^ (-(1 / r)) * ∑ j : Fin 4, hMat j k * c j))
          = (4 : ℝ) ^ (-(1 / r)) * ∑ k : Fin 4, ∑ j : Fin 4, (hMat i k * hMat j k) * c j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [mul_left_comm, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => by ring
        _ = (4 : ℝ) ^ (-(1 / r)) * ∑ j : Fin 4, (∑ k : Fin 4, hMat i k * hMat j k) * c j := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
        _ = (4 : ℝ) ^ (-(1 / r)) * (4 * c i) := by
              congr 1
              simp_rw [hMat_row_orth]
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Ne.symm hji]
              · intro h; exact absurd (Finset.mem_univ i) h
    rw [hsum]
    have h4 : (4 : ℝ) ^ (1 / r - 1) * (4 : ℝ) ^ (-(1 / r)) * 4 = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
      have hexp : (1 / r - 1) + -(1 / r) = -1 := by ring
      rw [hexp, Real.rpow_neg_one]; norm_num
    calc (4 : ℝ) ^ (1 / r - 1) * ((4 : ℝ) ^ (-(1 / r)) * (4 * c i))
        = ((4 : ℝ) ^ (1 / r - 1) * (4 : ℝ) ^ (-(1 / r)) * 4) * c i := by ring
      _ = c i := by rw [h4, one_mul]
  -- Translate K by -t so that yCoord is centered in [-w i, w i]
  have hshift_part : ∃ parts : Fin 16 → Set (E p),
      (⋃ i, parts i) = (fun x : E p => (1 : ℝ) • x + (-t)) '' K ∧
      ∀ i, Metric.diam (parts i) < Metric.diam ((fun x : E p => (1 : ℝ) • x + (-t)) '' K) := by
    let K' : Set (E p) := (fun x : E p => (1 : ℝ) • x + (-t)) '' K
    have hK'c : IsCompact K' := hKc.image (by fun_prop)
    have hK'b : Bornology.IsBounded K' := hK'c.isBounded
    have hK'D : Metric.diam K' = 2 := by
      rw [diam_image_affine hKb one_pos (-t), one_mul, hD]
    rw [hK'D]
    have hyK' : ∀ x ∈ K', ∀ i : Fin 4, -w i ≤ yCoord r x i ∧ yCoord r x i ≤ w i := by
      rintro _ ⟨x, hx, rfl⟩ i
      dsimp only
      have hsub : (1 : ℝ) • x + (-t) = x - t := by rw [one_smul, sub_eq_add_neg]
      rw [hsub, yCoord_sub, hyt]
      have hlo : m i ≤ yCoord r x i := hmin i hx
      have hhi : yCoord r x i ≤ M i := hmax i hx
      constructor <;> dsimp only [w, c] <;> linarith
    have hw_le : ∀ i : Fin 4, w i ≤ 1 := by
      intro i
      have h1 : M i - m i = yCoord r (a i - b i) i := (yCoord_sub r (a i) (b i) i).symm
      have h2 : |yCoord r (a i - b i) i| ≤ ‖a i - b i‖ := abs_yCoord_le_norm hr1 _ i
      have h3 : ‖a i - b i‖ ≤ 2 := by
        rw [← dist_eq_norm, ← hD]
        exact Metric.dist_le_diam_of_mem hKb (ha i) (hb i)
      have h4 : M i - m i ≤ 2 := le_trans (h1 ▸ le_abs_self _) (h2.trans h3)
      dsimp only [w]; linarith
    have hw_nonneg : ∀ i : Fin 4, 0 ≤ w i := by
      intro i
      have h1 : m i ≤ M i := hmin i (ha i)
      dsimp only [w]; linarith
    let Q : (Fin 4 → Bool) → Set (E p) := fun s =>
      {x ∈ K' | ∀ i : Fin 4, if s i then 0 ≤ yCoord r x i else yCoord r x i ≤ 0}
    have hQ_union : (⋃ i : Fin 16, Q (equivBits i)) = K' := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩; exact hi.1
      · intro hx
        let s : Fin 4 → Bool := fun i => decide (0 ≤ yCoord r x i)
        refine ⟨equivBits.symm s, ?_⟩
        rw [Equiv.apply_symm_apply]
        refine ⟨hx, fun i => ?_⟩
        by_cases h0 : 0 ≤ yCoord r x i
        · simp [s, h0]
        · simp [s, h0]; linarith
    have hQ_diff : ∀ s x x', x ∈ Q s → x' ∈ Q s → ∀ i : Fin 4,
        |yCoord r (x - x') i| ≤ w i := by
      intro s x x' hx hx' i
      rw [yCoord_sub]
      have hx1 := hyK' x hx.1 i
      have hx2 := hyK' x' hx'.1 i
      have hs1 := hx.2 i
      have hs2 := hx'.2 i
      cases hsi : s i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hs1 hs2
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    refine ⟨fun i => Q (equivBits i), hQ_union, ?_⟩
    by_cases hlt : ∃ i0 : Fin 4, w i0 < 1
    · -- Subcase 1: some width w i0 < 1
      rcases hlt with ⟨i0, hi0⟩
      intro idx
      set s := equivBits idx
      have hle : Metric.diam (Q s) ≤ Real.sqrt (3 + w i0 ^ 2) := by
        refine Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx x' hx' => ?_
        rw [dist_eq_norm]
        refine le_trans (norm_le_l2_yCoord hr0 hr2 (x - x')) (Real.sqrt_le_sqrt ?_)
        have hsum : (∑ i : Fin 4, yCoord r (x - x') i ^ 2) ≤
            ∑ i : Fin 4, if i = i0 then w i0 ^ 2 else 1 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hdi : |yCoord r (x - x') i| ≤ w i := hQ_diff s x x' hx hx' i
          split_ifs with hi
          · subst hi
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hdi 2
          · rw [← sq_abs]
            have h1 : |yCoord r (x - x') i| ≤ 1 := hdi.trans (hw_le i)
            nlinarith [abs_nonneg (yCoord r (x - x') i)]
        have heval : (∑ i : Fin 4, if i = i0 then w i0 ^ 2 else (1 : ℝ)) = 3 + w i0 ^ 2 := by
          fin_cases i0 <;> simp [Fin.sum_univ_four] <;> ring
        linarith
      have hlt2 : Real.sqrt (3 + w i0 ^ 2) < 2 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [hw_nonneg i0])
      exact lt_of_le_of_lt hle hlt2
    · -- Subcase 2: w i = 1 for all i : Fin 4
      push Not at hlt
      have hw_eq : ∀ i : Fin 4, w i = 1 := fun i => le_antisymm (hw_le i) (hlt i)
      have hyK'1 : ∀ x ∈ K', ∀ i : Fin 4, -1 ≤ yCoord r x i ∧ yCoord r x i ≤ 1 := by
        intro x hx i
        simpa [hw_eq i] using hyK' x hx i
      have ha' : ∀ i : Fin 4, ∃ u ∈ K', yCoord r u i = 1 := by
        intro i
        refine ⟨(1 : ℝ) • a i + (-t), ⟨a i, ha i, rfl⟩, ?_⟩
        rw [one_smul, ← sub_eq_add_neg, yCoord_sub, hyt]
        have hwi := hw_eq i
        dsimp only [w, c, M, m] at hwi ⊢
        linarith
      have hb' : ∀ i : Fin 4, ∃ v ∈ K', yCoord r v i = -1 := by
        intro i
        refine ⟨(1 : ℝ) • b i + (-t), ⟨b i, hb i, rfl⟩, ?_⟩
        rw [one_smul, ← sub_eq_add_neg, yCoord_sub, hyt]
        have hwi := hw_eq i
        dsimp only [w, c, M, m] at hwi ⊢
        linarith
      intro idx
      exact diam_quadrant_lt_two_of_full_cube hr1 hr2 hK'c hK'D hyK'1 ha' hb' (equivBits idx)
  have hback := pull_back_partition hKb one_pos (-t) hshift_part
  simpa [hD] using hback

/-! ### Case 4: p = 1 (explicit 12-part covering of the 8-slab intersection) -/

private def uEven (i k : Fin 4) : ℝ :=
  if (i = 1 ∧ (k = 0 ∨ k = 1)) ∨ (i = 2 ∧ (k = 1 ∨ k = 2)) ∨ (i = 3 ∧ (k = 0 ∨ k = 2))
  then -1 else 1

private lemma uEven_abs (i k : Fin 4) : |uEven i k| = 1 := by
  fin_cases i <;> fin_cases k <;> simp [uEven]

private lemma uEven_sq (i k : Fin 4) : uEven i k ^ 2 = 1 := by
  fin_cases i <;> fin_cases k <;> simp [uEven]

private lemma norm_eq_sum_l1 (x : E 1) : ‖x‖ = ∑ k : Fin 4, |x.ofLp k| := by
  have h1 : (0 : ℝ) < (1 : ENNReal).toReal := by norm_num
  rw [PiLp.norm_eq_sum h1]
  simp [Real.norm_eq_abs]

private def dot1 (v : Fin 4 → ℝ) (x : E 1) : ℝ :=
  ∑ k : Fin 4, v k * x.ofLp k

private lemma dot1_sub (v : Fin 4 → ℝ) (x y : E 1) :
    dot1 v (x - y) = dot1 v x - dot1 v y := by
  simp only [dot1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  change v k * (x.ofLp k - y.ofLp k) = v k * x.ofLp k - v k * y.ofLp k
  ring

private lemma continuous_dot1 (v : Fin 4 → ℝ) : Continuous (dot1 v) := by
  unfold dot1
  exact continuous_finsetSum _ fun k _ =>
    continuous_const.mul (PiLp.continuous_apply 1 (fun _ : Fin 4 => ℝ) k)

private lemma abs_dot1_le_norm (v : Fin 4 → ℝ) (hv : ∀ k, |v k| = 1) (x : E 1) :
    |dot1 v x| ≤ ‖x‖ := by
  rw [norm_eq_sum_l1]
  calc |∑ k : Fin 4, v k * x.ofLp k|
      ≤ ∑ k : Fin 4, |v k * x.ofLp k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin 4, |x.ofLp k| := by
        refine Finset.sum_congr rfl fun k _ => by rw [abs_mul, hv k, one_mul]

private lemma sign_classify (s : Fin 4 → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1) :
    (∃ i : Fin 4, (∀ k, s k = hMat i k) ∨ (∀ k, s k = -hMat i k)) ∨
    (∃ i : Fin 4, (∀ k, s k = uEven i k) ∨ (∀ k, s k = -uEven i k)) := by
  rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;>
  rcases hs 2 with h2 | h2 <;> rcases hs 3 with h3 | h3
  · right; exact ⟨0, Or.inl fun k => by fin_cases k <;> simp [uEven, h0, h1, h2, h3]⟩
  · left; exact ⟨0, Or.inl fun k => by fin_cases k <;> simp [hMat, h0, h1, h2, h3]⟩
  · left; exact ⟨3, Or.inl fun k => by fin_cases k <;> simp [hMat, h0, h1, h2, h3]⟩
  · right; exact ⟨1, Or.inr fun k => by fin_cases k <;> simp [uEven, h0, h1, h2, h3]⟩
  · left; exact ⟨2, Or.inl fun k => by fin_cases k <;> simp [hMat, h0, h1, h2, h3]⟩
  · right; exact ⟨3, Or.inr fun k => by fin_cases k <;> simp [uEven, h0, h1, h2, h3]⟩
  · right; exact ⟨2, Or.inl fun k => by fin_cases k <;> simp [uEven, h0, h1, h2, h3]⟩
  · left; exact ⟨1, Or.inr fun k => by fin_cases k <;> simp [hMat, h0, h1, h2, h3]⟩
  · left; exact ⟨1, Or.inl fun k => by fin_cases k <;> simp [hMat, h0, h1, h2, h3]⟩
  · right; exact ⟨2, Or.inr fun k => by fin_cases k <;> simp [uEven, h0, h1, h2, h3]⟩
  · right; exact ⟨3, Or.inl fun k => by fin_cases k <;> simp [uEven, h0, h1, h2, h3]⟩
  · left; exact ⟨2, Or.inr fun k => by fin_cases k <;> simp [hMat, h0, h1, h2, h3]⟩
  · right; exact ⟨1, Or.inl fun k => by fin_cases k <;> simp [uEven, h0, h1, h2, h3]⟩
  · left; exact ⟨3, Or.inr fun k => by fin_cases k <;> simp [hMat, h0, h1, h2, h3]⟩
  · left; exact ⟨0, Or.inr fun k => by fin_cases k <;> simp [hMat, h0, h1, h2, h3]⟩
  · right; exact ⟨0, Or.inr fun k => by fin_cases k <;> simp [uEven, h0, h1, h2, h3]⟩

private lemma cap0_dist_le {x y : E 1}
    (hx_odd : ∀ j : Fin 4, |dot1 (hMat j) x| ≤ 1)
    (hy_odd : ∀ j : Fin 4, |dot1 (hMat j) y| ≤ 1)
    (hx_cap : (9 : ℝ) / 8 ≤ dot1 (uEven 0) x)
    (hy_cap : (9 : ℝ) / 8 ≤ dot1 (uEven 0) y) :
    ‖x - y‖ ≤ (7 : ℝ) / 4 := by
  -- Extract bounds on all 8 functionals for any z in the cap
  have hbounds : ∀ z : E 1, (∀ j : Fin 4, |dot1 (hMat j) z| ≤ 1) →
      (9 : ℝ) / 8 ≤ dot1 (uEven 0) z →
      (dot1 (uEven 0) z ≤ 2) ∧
      (∀ j : Fin 4, -(3 : ℝ) / 4 ≤ dot1 (hMat j) z ∧ dot1 (hMat j) z ≤ 1) ∧
      (∀ j : Fin 4, j ≠ 0 → -(7 : ℝ) / 8 ≤ dot1 (uEven j) z ∧ dot1 (uEven j) z ≤ (7 : ℝ) / 8) := by
    intro z hodd hcap
    have ho0 := abs_le.mp (hodd 0)
    have ho1 := abs_le.mp (hodd 1)
    have ho2 := abs_le.mp (hodd 2)
    have ho3 := abs_le.mp (hodd 3)
    simp [dot1, Fin.sum_univ_four, hMat, uEven] at ho0 ho1 ho2 ho3 hcap
    refine ⟨?_, ?_, ?_⟩
    · simp [dot1, Fin.sum_univ_four, uEven]
      linarith
    · intro j
      fin_cases j <;> simp [dot1, Fin.sum_univ_four, hMat] <;>
        constructor <;> linarith
    · intro j hj
      fin_cases j
      · exact absurd rfl hj
      · simp [dot1, Fin.sum_univ_four, uEven]; constructor <;> linarith
      · simp [dot1, Fin.sum_univ_four, uEven]; constructor <;> linarith
      · simp [dot1, Fin.sum_univ_four, uEven]; constructor <;> linarith
  have hbx := hbounds x hx_odd hx_cap
  have hby := hbounds y hy_odd hy_cap
  let s : Fin 4 → ℝ := fun k => if 0 ≤ (x - y).ofLp k then 1 else -1
  have hs : ∀ k, s k = 1 ∨ s k = -1 := fun k => by
    dsimp only [s]; split_ifs <;> simp
  have hnorm_eq : ‖x - y‖ = dot1 s (x - y) := by
    rw [norm_eq_sum_l1]
    unfold dot1
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [s]
    split_ifs with hk
    · rw [abs_of_nonneg hk, one_mul]
    · rw [abs_of_neg (lt_of_not_ge hk)]; ring
  rw [hnorm_eq]
  rcases sign_classify s hs with ⟨j, hj | hj⟩ | ⟨j, hj | hj⟩
  · have hdot : dot1 s (x - y) = dot1 (hMat j) x - dot1 (hMat j) y := by
      rw [← dot1_sub]; exact Finset.sum_congr rfl fun k _ => by rw [hj k]
    rw [hdot]; linarith [(hbx.2.1 j).1, (hbx.2.1 j).2, (hby.2.1 j).1, (hby.2.1 j).2]
  · have hdot : dot1 s (x - y) = -(dot1 (hMat j) x - dot1 (hMat j) y) := by
      rw [← dot1_sub]; unfold dot1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hj k]; ring
    rw [hdot]; linarith [(hbx.2.1 j).1, (hbx.2.1 j).2, (hby.2.1 j).1, (hby.2.1 j).2]
  · have hdot : dot1 s (x - y) = dot1 (uEven j) x - dot1 (uEven j) y := by
      rw [← dot1_sub]; exact Finset.sum_congr rfl fun k _ => by rw [hj k]
    rw [hdot]
    by_cases hj0 : j = 0
    · subst hj0; linarith [hbx.1, hby.1]
    · linarith [(hbx.2.2 j hj0).1, (hbx.2.2 j hj0).2, (hby.2.2 j hj0).1, (hby.2.2 j hj0).2]
  · have hdot : dot1 s (x - y) = -(dot1 (uEven j) x - dot1 (uEven j) y) := by
      rw [← dot1_sub]; unfold dot1; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [hj k]; ring
    rw [hdot]
    by_cases hj0 : j = 0
    · subst hj0; linarith [hbx.1, hby.1]
    · linarith [(hbx.2.2 j hj0).1, (hbx.2.2 j hj0).2, (hby.2.2 j hj0).1, (hby.2.2 j hj0).2]

private lemma cap_i_dist_le (i : Fin 4) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    {x y : E 1}
    (hx_odd : ∀ j : Fin 4, |dot1 (hMat j) x| ≤ 1)
    (hy_odd : ∀ j : Fin 4, |dot1 (hMat j) y| ≤ 1)
    (hx_cap : (9 : ℝ) / 8 ≤ σ * dot1 (uEven i) x)
    (hy_cap : (9 : ℝ) / 8 ≤ σ * dot1 (uEven i) y) :
    ‖x - y‖ ≤ (7 : ℝ) / 4 := by
  let flip : E 1 → E 1 := fun z => WithLp.toLp 1 (fun k : Fin 4 => (σ * uEven i k) * z.ofLp k)
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hflip_norm : ‖flip x - flip y‖ = ‖x - y‖ := by
    rw [norm_eq_sum_l1, norm_eq_sum_l1]
    refine Finset.sum_congr rfl fun k _ => ?_
    change |(σ * uEven i k) * x.ofLp k - (σ * uEven i k) * y.ofLp k| = |x.ofLp k - y.ofLp k|
    rw [← mul_sub, abs_mul, abs_mul, hσ_abs, uEven_abs, one_mul, one_mul]
  have hflip_odd : ∀ z : E 1, (∀ j : Fin 4, |dot1 (hMat j) z| ≤ 1) →
      ∀ j : Fin 4, |dot1 (hMat j) (flip z)| ≤ 1 := by
    intro z hz j
    have hprod : ∀ l : Fin 4, ∃ j' : Fin 4,
        (∀ k : Fin 4, hMat l k * uEven i k = hMat j' k) ∨
        (∀ k : Fin 4, hMat l k * uEven i k = -hMat j' k) := by
      intro l
      fin_cases i <;> fin_cases l
      · exact ⟨0, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨1, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨2, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨3, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨3, Or.inr fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨2, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨1, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨0, Or.inr fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨1, Or.inr fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨0, Or.inr fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨3, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨2, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨2, Or.inr fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨3, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨0, Or.inr fun k => by fin_cases k <;> simp [hMat, uEven]⟩
      · exact ⟨1, Or.inl fun k => by fin_cases k <;> simp [hMat, uEven]⟩
    rcases hprod j with ⟨j', hpos | hneg⟩
    · have heq : dot1 (hMat j) (flip z) = σ * dot1 (hMat j') z := by
        simp only [dot1, flip, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := hpos k
        calc hMat j k * (σ * uEven i k * z.ofLp k)
            = σ * ((hMat j k * uEven i k) * z.ofLp k) := by ring
          _ = σ * (hMat j' k * z.ofLp k) := by rw [hk]
      rw [heq, abs_mul, hσ_abs, one_mul]; exact hz j'
    · have heq : dot1 (hMat j) (flip z) = -σ * dot1 (hMat j') z := by
        simp only [dot1, flip, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk := hneg k
        calc hMat j k * (σ * uEven i k * z.ofLp k)
            = σ * ((hMat j k * uEven i k) * z.ofLp k) := by ring
          _ = -σ * (hMat j' k * z.ofLp k) := by rw [hk]; ring
      rw [heq, abs_mul, abs_neg, hσ_abs, one_mul]; exact hz j'
  have hflip_cap : ∀ z : E 1, dot1 (uEven 0) (flip z) = σ * dot1 (uEven i) z := by
    intro z
    have hu0 : ∀ k : Fin 4, uEven 0 k = 1 := fun k => by fin_cases k <;> simp [uEven]
    simp only [dot1, flip, hu0, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [← hflip_norm]
  exact cap0_dist_le (hflip_odd x hx_odd) (hflip_odd y hy_odd)
    (by rw [hflip_cap]; exact hx_cap) (by rw [hflip_cap]; exact hy_cap)

private lemma case_eq_one {K : Set (E 1)} (hKc : IsCompact K) (hKne : K.Nonempty)
    (hD : Metric.diam K = 2) :
    ∃ parts : Fin 16 → Set (E 1), (⋃ i, parts i) = K ∧ ∀ i, Metric.diam (parts i) < 2 := by
  have hKb : Bornology.IsBounded K := hKc.isBounded
  have hex_max_o : ∀ i : Fin 4, ∃ a ∈ K, IsMaxOn (dot1 (hMat i)) K a := fun i =>
    hKc.exists_isMaxOn hKne (continuous_dot1 (hMat i)).continuousOn
  have hex_min_o : ∀ i : Fin 4, ∃ b ∈ K, IsMinOn (dot1 (hMat i)) K b := fun i =>
    hKc.exists_isMinOn hKne (continuous_dot1 (hMat i)).continuousOn
  choose ao hao hmaxo using hex_max_o
  choose bo hbo hmino using hex_min_o
  let cO : Fin 4 → ℝ := fun i => (dot1 (hMat i) (bo i) + dot1 (hMat i) (ao i)) / 2
  let t : E 1 := WithLp.toLp 1 (fun k : Fin 4 => (1 / 4 : ℝ) * ∑ j : Fin 4, hMat j k * cO j)
  have hdot_t : ∀ i : Fin 4, dot1 (hMat i) t = cO i := by
    intro i
    simp only [dot1, t]
    calc (∑ k : Fin 4, hMat i k * ((1 / 4 : ℝ) * ∑ j : Fin 4, hMat j k * cO j))
        = (1 / 4 : ℝ) * ∑ k : Fin 4, ∑ j : Fin 4, (hMat i k * hMat j k) * cO j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = (1 / 4 : ℝ) * ∑ j : Fin 4, (∑ k : Fin 4, hMat i k * hMat j k) * cO j := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
      _ = (1 / 4 : ℝ) * (4 * cO i) := by
            congr 1
            simp_rw [hMat_row_orth]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Ne.symm hji]
            · intro h; exact absurd (Finset.mem_univ i) h
      _ = cO i := by ring
  have hshift_part : ∃ parts : Fin 16 → Set (E 1),
      (⋃ i, parts i) = (fun x : E 1 => (1 : ℝ) • x + (-t)) '' K ∧
      ∀ i, Metric.diam (parts i) < Metric.diam ((fun x : E 1 => (1 : ℝ) • x + (-t)) '' K) := by
    let K' : Set (E 1) := (fun x : E 1 => (1 : ℝ) • x + (-t)) '' K
    have hK'c : IsCompact K' := hKc.image (by fun_prop)
    have hK'ne : K'.Nonempty := hKne.image _
    have hK'b : Bornology.IsBounded K' := hK'c.isBounded
    have hK'D : Metric.diam K' = 2 := by
      rw [diam_image_affine hKb one_pos (-t), one_mul, hD]
    rw [hK'D]
    have hodd_bound : ∀ x ∈ K', ∀ i : Fin 4, |dot1 (hMat i) x| ≤ 1 := by
      rintro _ ⟨x, hx, rfl⟩ i
      dsimp only
      rw [one_smul, ← sub_eq_add_neg, dot1_sub, hdot_t]
      have hlo : dot1 (hMat i) (bo i) ≤ dot1 (hMat i) x := hmino i hx
      have hhi : dot1 (hMat i) x ≤ dot1 (hMat i) (ao i) := hmaxo i hx
      have hdiff : dot1 (hMat i) (ao i) - dot1 (hMat i) (bo i) ≤ 2 := by
        rw [← dot1_sub]
        have h1 := le_trans (le_abs_self _) (abs_dot1_le_norm (hMat i) (hMat_abs i) (ao i - bo i))
        have h2 : ‖ao i - bo i‖ ≤ 2 := by
          rw [← dist_eq_norm, ← hD]
          exact Metric.dist_le_diam_of_mem hKb (hao i) (hbo i)
        linarith
      rw [abs_le]; constructor <;> dsimp only [cO] <;> linarith
    have hex_max_e : ∀ i : Fin 4, ∃ a ∈ K', IsMaxOn (dot1 (uEven i)) K' a := fun i =>
      hK'c.exists_isMaxOn hK'ne (continuous_dot1 (uEven i)).continuousOn
    have hex_min_e : ∀ i : Fin 4, ∃ b ∈ K', IsMinOn (dot1 (uEven i)) K' b := fun i =>
      hK'c.exists_isMinOn hK'ne (continuous_dot1 (uEven i)).continuousOn
    choose ae hae hmaxe using hex_max_e
    choose be hbe hmine using hex_min_e
    let dE : Fin 4 → ℝ := fun i => (dot1 (uEven i) (be i) + dot1 (uEven i) (ae i)) / 2
    let σ : Fin 4 → ℝ := fun i => if 0 < dE i then 1 else -1
    have hσ_sign : ∀ i : Fin 4, σ i = 1 ∨ σ i = -1 := fun i => by
      dsimp only [σ]; split_ifs <;> simp
    have heven_bound : ∀ x ∈ K', ∀ i : Fin 4, |dot1 (uEven i) x - dE i| ≤ 1 := by
      intro x hx i
      have hlo : dot1 (uEven i) (be i) ≤ dot1 (uEven i) x := hmine i hx
      have hhi : dot1 (uEven i) x ≤ dot1 (uEven i) (ae i) := hmaxe i hx
      have hdiff : dot1 (uEven i) (ae i) - dot1 (uEven i) (be i) ≤ 2 := by
        rw [← dot1_sub]
        have h1 := le_trans (le_abs_self _) (abs_dot1_le_norm (uEven i) (uEven_abs i) (ae i - be i))
        have h2 : ‖ae i - be i‖ ≤ 2 := by
          rw [← dist_eq_norm, ← hK'D]
          exact Metric.dist_le_diam_of_mem hK'b (hae i) (hbe i)
        linarith
      rw [abs_le]; constructor <;> dsimp only [dE] <;> linarith
    -- Define the 8 ball centers +- (1/4) e_k
    let center : Fin 4 → ℝ → E 1 := fun k s =>
      WithLp.toLp 1 (fun j : Fin 4 => if j = k then s / 4 else 0)
    let ballPart : Fin 4 → ℝ → Set (E 1) := fun k s =>
      {x ∈ K' | dist x (center k s) ≤ (7 : ℝ) / 8}
    let capPart : Fin 4 → Set (E 1) := fun i =>
      {x ∈ K' | (9 : ℝ) / 8 ≤ σ i * dot1 (uEven i) x}
    let parts : Fin 16 → Set (E 1) := fun idx =>
      if h1 : idx.val < 4 then ballPart ⟨idx.val, h1⟩ 1
      else if h2 : idx.val < 8 then ballPart ⟨idx.val - 4, by omega⟩ (-1)
      else if h3 : idx.val < 12 then capPart ⟨idx.val - 8, by omega⟩
      else ∅
    refine ⟨parts, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨idx, hidx⟩
        dsimp only [parts] at hidx
        split_ifs at hidx with h1 h2 h3
        · exact hidx.1
        · exact hidx.1
        · exact hidx.1
        · exact False.elim hidx
      · intro hx
        by_cases hnorm : ‖x‖ ≤ (9 : ℝ) / 8
        · -- Pick coordinate k maximizing |x_k|
          obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 4 => |x.ofLp j|)
            Finset.univ_nonempty
          have h4k : ‖x‖ ≤ 4 * |x.ofLp k| := by
            rw [norm_eq_sum_l1]
            calc (∑ j : Fin 4, |x.ofLp j|) ≤ ∑ _j : Fin 4, |x.ofLp k| :=
                  Finset.sum_le_sum fun j _ => hkmax j (Finset.mem_univ j)
              _ = 4 * |x.ofLp k| := by simp
          let s : ℝ := if 0 ≤ x.ofLp k then 1 else -1
          have hdist_le : dist x (center k s) ≤ (7 : ℝ) / 8 := by
            rw [dist_eq_norm, norm_eq_sum_l1]
            have hsum_split : (∑ j : Fin 4, |(x - center k s).ofLp j|) =
                |x.ofLp k - s / 4| + (‖x‖ - |x.ofLp k|) := by
              rw [norm_eq_sum_l1]
              have h1 : (∑ j : Fin 4, |(x - center k s).ofLp j|) + |x.ofLp k| =
                  |x.ofLp k - s / 4| + ∑ j : Fin 4, |x.ofLp j| := by
                fin_cases k <;> simp [center, Fin.sum_univ_four] <;> ring
              linarith
            rw [hsum_split]
            have habs_k : |x.ofLp k - s / 4| = |(|x.ofLp k| - 1 / 4)| := by
              dsimp only [s]
              split_ifs with hxk
              · rw [abs_of_nonneg hxk]
              · have hlt := lt_of_not_ge hxk
                rw [abs_of_neg hlt]
                have heq : x.ofLp k - -1 / 4 = -(-x.ofLp k - 1 / 4) := by ring
                rw [heq, abs_neg]
            rw [habs_k]
            by_cases hk14 : (1 : ℝ) / 4 ≤ |x.ofLp k|
            · rw [abs_of_nonneg (by linarith)]; linarith
            · rw [abs_of_neg (by linarith)]; linarith
          by_cases hxk : 0 ≤ x.ofLp k
          · refine ⟨⟨k.val, by omega⟩, ?_⟩
            have hs1 : s = 1 := by simp [s, hxk]
            dsimp only [parts]
            rw [dif_pos k.isLt]
            exact ⟨hx, by rwa [hs1] at hdist_le⟩
          · refine ⟨⟨k.val + 4, by omega⟩, ?_⟩
            have hsm1 : s = -1 := by simp [s, hxk]
            dsimp only [parts]
            rw [dif_neg (by omega), dif_pos (by omega)]
            have hidx_eq : (⟨k.val + 4 - 4, by omega⟩ : Fin 4) = k := by
              ext; simp
            rw [hidx_eq]
            exact ⟨hx, by rwa [hsm1] at hdist_le⟩
        · -- ||x||_1 > 9/8: some even-sign functional exceeds 9/8 with the forced sign sigma i
          push Not at hnorm
          let s : Fin 4 → ℝ := fun k => if 0 ≤ x.ofLp k then 1 else -1
          have hs : ∀ k, s k = 1 ∨ s k = -1 := fun k => by
            dsimp only [s]; split_ifs <;> simp
          have hdot_norm : dot1 s x = ‖x‖ := by
            rw [norm_eq_sum_l1]
            unfold dot1
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [s]
            split_ifs with hk
            · rw [abs_of_nonneg hk, one_mul]
            · rw [abs_of_neg (lt_of_not_ge hk)]; ring
          rcases sign_classify s hs with ⟨j, hj | hj⟩ | ⟨i, hi | hi⟩
          · exfalso
            have h1 : dot1 (hMat j) x = ‖x‖ := by
              rw [← hdot_norm]; exact Finset.sum_congr rfl fun k _ => by rw [hj k]
            have h2 := le_trans (le_abs_self _) (hodd_bound x hx j)
            linarith
          · exfalso
            have h1 : -dot1 (hMat j) x = ‖x‖ := by
              rw [← hdot_norm]; unfold dot1; rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun k _ => by rw [hj k]; ring
            have h2 := (abs_le.mp (hodd_bound x hx j)).1
            linarith
          · have h1 : dot1 (uEven i) x = ‖x‖ := by
              rw [← hdot_norm]; exact Finset.sum_congr rfl fun k _ => by rw [hi k]
            have hdpos : 0 < dE i := by
              have h2 := (abs_le.mp (heven_bound x hx i)).2
              linarith
            have hσ1 : σ i = 1 := by simp [σ, hdpos]
            refine ⟨⟨i.val + 8, by omega⟩, ?_⟩
            dsimp only [parts]
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hidx_eq : (⟨i.val + 8 - 8, by omega⟩ : Fin 4) = i := by ext; simp
            rw [hidx_eq]
            exact ⟨hx, by rw [hσ1, one_mul, h1]; linarith⟩
          · have h1 : -dot1 (uEven i) x = ‖x‖ := by
              rw [← hdot_norm]; unfold dot1; rw [← Finset.sum_neg_distrib]
              exact Finset.sum_congr rfl fun k _ => by rw [hi k]; ring
            have hdnonpos : ¬ 0 < dE i := by
              have h2 := (abs_le.mp (heven_bound x hx i)).1
              linarith
            have hσm1 : σ i = -1 := by simp [σ, hdnonpos]
            refine ⟨⟨i.val + 8, by omega⟩, ?_⟩
            dsimp only [parts]
            rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
            have hidx_eq : (⟨i.val + 8 - 8, by omega⟩ : Fin 4) = i := by ext; simp
            rw [hidx_eq]
            exact ⟨hx, by rw [hσm1]; linarith⟩
    · intro idx
      dsimp only [parts]
      split_ifs with h1 h2 h3
      · have hle : Metric.diam (ballPart ⟨idx.val, h1⟩ 1) ≤ (7 : ℝ) / 4 := by
          refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy => ?_
          have htri := dist_triangle_right x y (center ⟨idx.val, h1⟩ 1)
          linarith [hx.2, hy.2]
        linarith
      · have hle : Metric.diam (ballPart ⟨idx.val - 4, by omega⟩ (-1)) ≤ (7 : ℝ) / 4 := by
          refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy => ?_
          have htri := dist_triangle_right x y (center ⟨idx.val - 4, by omega⟩ (-1))
          linarith [hx.2, hy.2]
        linarith
      · have hle : Metric.diam (capPart ⟨idx.val - 8, by omega⟩) ≤ (7 : ℝ) / 4 := by
          refine Metric.diam_le_of_forall_dist_le (by norm_num) fun x hx y hy => ?_
          rw [dist_eq_norm]
          exact cap_i_dist_le ⟨idx.val - 8, by omega⟩ (σ ⟨idx.val - 8, by omega⟩)
            (hσ_sign _) (hodd_bound x hx.1) (hodd_bound y hy.1) hx.2 hy.2
        linarith
      · rw [Metric.diam_empty]; norm_num
  have hback := pull_back_partition hKb one_pos (-t) hshift_part
  simpa [hD] using hback

/-! ### Main assembly -/

private theorem main_proof :
    ∀ (p : ENNReal) [Fact (1 ≤ p)] (X : Set (FourDimensionalLp p)),
      Bornology.IsBounded X →
      X.Subsingleton ∨
        ∃ parts : Fin 16 → Set (FourDimensionalLp p),
          (⋃ i, parts i) = X ∧ ∀ i, Metric.diam (parts i) < Metric.diam X := by
  intro p hp X hb
  by_cases hss : X.Subsingleton
  · exact Or.inl hss
  · right
    refine reduce_to_compact hb ?_
    set K := closure X
    have hKc : IsCompact K := isCompact_closure_of_isBounded hb
    have hKb : Bornology.IsBounded K := hKc.isBounded
    have hDpos : 0 < Metric.diam K := by
      rw [Metric.diam_closure]
      exact diam_pos_of_not_subsingleton hb hss
    have hKne : K.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, Metric.diam_empty] at hDpos
      exact lt_irrefl 0 hDpos
    by_cases hgt2 : (2 : ENNReal) < p
    · exact case_gt_two hgt2 hKc hKne hDpos
    · have hp2 : p ≤ 2 := le_of_not_gt hgt2
      have hp1_le : (1 : ENNReal) ≤ p := hp.out
      -- Rescale K to diameter 2
      set c : ℝ := 2 / Metric.diam K
      have hc : 0 < c := by positivity
      refine pull_back_partition hKb hc (0 : E p) ?_
      let K2 : Set (E p) := (fun x : E p => c • x + 0) '' K
      have hK2c : IsCompact K2 := hKc.image (by fun_prop)
      have hK2ne : K2.Nonempty := hKne.image _
      have hK2D : Metric.diam K2 = 2 := by
        rw [diam_image_affine hKb hc 0]
        dsimp only [c]
        field_simp
      rw [hK2D]
      by_cases h1 : p = 1
      · subst h1
        exact case_eq_one hK2c hK2ne hK2D
      · have hp1 : (1 : ENNReal) < p := lt_of_le_of_ne hp1_le (Ne.symm h1)
        exact case_one_lt_le_two hp1 hp2 hK2c hK2ne hK2D

end Proof

end OMA.S_arxiv_2206_15277

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_15277.main :=
  OMA.S_arxiv_2206_15277.Proof.main_proof
