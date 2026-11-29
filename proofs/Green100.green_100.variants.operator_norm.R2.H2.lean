import OMAReductions.R_Green100_green_100_variants_operator_norm_R2
import Mathlib

/-!
证明目标（Green100.green_100.variants.operator_norm.R2.H2）：
若可数群 `G` 的子群 `L` 满足 Property (FH)，且 `u ∈ G` 满足 `u L u⁻¹ ⊆ L`，`c ∈ G` 与 `L` 中所有元素交换，
则对 `G` 的任意算子范数渐近酉表示序列 `φ`，由交换子 `(u c u⁻¹) l (u c u⁻¹)⁻¹ l⁻¹` 正规生成的子群中的每个元素 `z`
都在归一化 Hilbert-Schmidt 距离下趋于单位元：`hsDist (φ j z) 1 → 0`。

证明结构：
1. Property (FH) 推出 Kazhdan 对 `(F, ε)`（通过 `lp` 希尔伯特直和上的 1-上循环反证）。
2. 由 Kazhdan 对得到对称平均算子 `S_F = (1/2)(I + T_F)` 在正交补上的严格谱隙 `‖S_F|_{Fixᗮ}‖ ≤ 1 - δ`。
3. 构造有限维矩阵 Hilbert 空间 `H d j = EuclideanSpace ℂ (Fin (d j) × Fin (d j))` 及其超滤子完备化 `UltraHilb`。
4. 构造有界算子序列商 Banach 环 `OpQuot d`，证明其完备性与直接有限性 `a * b = 1 → b * a = 1`。
5. 通过超滤子表示得到 `S_F^m` 在 `OpQuot d` 中收敛到 Kazhdan 幂等元 `p`，利用直接有限性推出 `p = σ u * p * σ u⁻¹`。
6. 将 `p = q` 作用到归一化 HS 向量上推出单个生成元塌缩，再由 `hsDist` 的酉不变性与 `hsDist ≤ opDist` 推广到整个正规闭包。
-/

namespace Green100R2H2Proof
noncomputable section

open Filter Finset Green100
open scoped Topology

/- ### 模块 1：Property (FH) 推出 Kazhdan 对 `(F, ε)` -/

/-- 由可数群上的 Property (FH) 导出有限对称 Kazhdan 生成集 `F` 与常数 `ε > 0` -/
private lemma property_T_of_FH {L : Type} [Group L] [Countable L]
    (hFH : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (ρ : L →* E ≃ₗᵢ[ℂ] E) (b : L → E), (∀ g h, b (g * h) = b g + ρ g (b h)) →
      ∃ v : E, ∀ g, b g = ρ g v - v) :
    ∃ (F : Finset L) (ε : ℝ), 0 < ε ∧ (1 : L) ∈ F ∧ (∀ a ∈ F, a⁻¹ ∈ F) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (ρ : L →* E ≃ₗᵢ[ℂ] E),
        (∀ v : E, (∀ a : L, ρ a v = v) → v = 0) →
        ∀ v : E, ∃ a ∈ F, ε * ‖v‖ ≤ ‖ρ a v - v‖ := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat L
  -- 构造递增的有限对称集列 F n，覆盖整个群 L
  let F : ℕ → Finset L := fun n =>
    insert (1 : L) (((Finset.range n).image enum) ∪ ((Finset.range n).image (fun k => (enum k)⁻¹)))
  have hF_one : ∀ n, (1 : L) ∈ F n := fun n => Finset.mem_insert_self _ _
  have hF_symm : ∀ n a, a ∈ F n → a⁻¹ ∈ F n := by
    intro n a ha
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range] at ha ⊢
    rcases ha with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · left; simp
    · right; right; exact ⟨k, hk, rfl⟩
    · right; left; exact ⟨k, hk, (inv_inv _).symm⟩
  have hF_cov : ∀ a : L, ∃ N : ℕ, ∀ n ≥ N, a ∈ F n := by
    intro a
    obtain ⟨k, rfl⟩ := henum a
    refine ⟨k + 1, fun n hn => ?_⟩
    simp only [F, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    right; left; exact ⟨k, by omega, rfl⟩
  by_contra hno
  push Not at hno
  -- 对每个 n，存在无非零不变向量的酉表示 (E_n, ρ_n) 和单位向量 v_n，在 F n 上位移 < (1/4)^n
  have hex : ∀ n : ℕ, ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
      (_ : CompleteSpace E) (ρ : L →* E ≃ₗᵢ[ℂ] E) (v : E),
      (∀ w : E, (∀ a : L, ρ a w = w) → w = 0) ∧ ‖v‖ = 1 ∧
      ∀ a ∈ F n, ‖ρ a v - v‖ < (1 / 4 : ℝ) ^ n := by
    intro n
    obtain ⟨E, hN, hI, hC, ρ, hfix, v, hv⟩ :=
      hno (F n) ((1 / 4 : ℝ) ^ n) (by positivity) (hF_one n) (hF_symm n)
    have hv0 : v ≠ 0 := by
      intro h0
      subst h0
      have h1 := hv 1 (hF_one n)
      simp at h1
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    let u : E := ((‖v‖⁻¹ : ℝ) : ℂ) • v
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    refine ⟨E, hN, hI, hC, ρ, u, hfix, hu_norm, fun a ha => ?_⟩
    have hlt := hv a ha
    have heq : ρ a u - u = ((‖v‖⁻¹ : ℝ) : ℂ) • (ρ a v - v) := by
      simp only [u, map_smul, smul_sub]
    rw [heq, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)]
    rw [inv_mul_lt_iff₀ hnorm_pos]
    linarith
  choose E hN hI hC ρ v hfix hv_norm hv_small using hex
  let _ : ∀ n, NormedAddCommGroup (E n) := hN
  let _ : ∀ n, InnerProductSpace ℂ (E n) := hI
  let _ : ∀ n, CompleteSpace (E n) := hC
  -- 构造 ℓ² 直和空间 E_tot := lp E 2 及其上的酉表示 ρ_tot
  let E_tot := lp E 2
  have h2_ge1 : (1 : ENNReal) ≤ 2 := by norm_num
  have : Fact ((1 : ENNReal) ≤ 2) := ⟨h2_ge1⟩
  let ρ_tot : L →* E_tot ≃ₗᵢ[ℂ] E_tot :=
    { toFun := fun g =>
        { toFun := fun x =>
            ⟨fun n => ρ n g (x n), by
              have hx : Memℓp (fun n => x n) 2 := x.2
              change Memℓp (fun n => ρ n g (x n)) 2
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hx ⊢
              simpa [LinearIsometryEquiv.norm_map] using hx⟩
          invFun := fun x =>
            ⟨fun n => ρ n g⁻¹ (x n), by
              have hx : Memℓp (fun n => x n) 2 := x.2
              change Memℓp (fun n => ρ n g⁻¹ (x n)) 2
              rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)] at hx ⊢
              simpa [LinearIsometryEquiv.norm_map] using hx⟩
          left_inv := fun x => by
            ext n
            change ρ n g⁻¹ (ρ n g (x n)) = x n
            calc ρ n g⁻¹ (ρ n g (x n)) = (ρ n g⁻¹ * ρ n g) (x n) := rfl
              _ = ρ n (g⁻¹ * g) (x n) := by rw [← map_mul]
              _ = x n := by simp
          right_inv := fun x => by
            ext n
            change ρ n g (ρ n g⁻¹ (x n)) = x n
            calc ρ n g (ρ n g⁻¹ (x n)) = (ρ n g * ρ n g⁻¹) (x n) := rfl
              _ = ρ n (g * g⁻¹) (x n) := by rw [← map_mul]
              _ = x n := by simp
          map_add' := fun x y => by ext n; exact map_add (ρ n g) (x n) (y n)
          map_smul' := fun c x => by ext n; exact map_smul (ρ n g) c (x n)
          norm_map' := fun x => by
            rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
              lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
            congr 1; congr 1; ext n
            change ‖ρ n g (x n)‖ ^ (2 : ENNReal).toReal = ‖x n‖ ^ (2 : ENNReal).toReal
            rw [(ρ n g).norm_map] }
      map_one' := by
        ext x n
        change ρ n 1 (x n) = x n
        simp
      map_mul' := fun g h => by
        ext x n
        change ρ n (g * h) (x n) = ρ n g (ρ n h (x n))
        simp [map_mul] }
  -- 构造加权 1-上循环 b g n := 2^n • (ρ n g (v n) - v n)
  have hb_mem : ∀ g : L, Memℓp (fun n : ℕ => ((2 : ℝ) ^ n : ℂ) • (ρ n g (v n) - v n)) 2 := by
    intro g
    obtain ⟨N, hN_cov⟩ := hF_cov g
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat]
    have hgeom : Summable (fun n : ℕ => ((1 / 4 : ℝ) ^ n)) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => (1 / 4 : ℝ) ^ n) hgeom ?_
    rw [Nat.cofinite_eq_atTop, eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    have hlt := hv_small n g (hN_cov n hn)
    have h2c : ‖((2 : ℝ) ^ n : ℂ)‖ = (2 : ℝ) ^ n := by
      have hcast : ((2 : ℝ) ^ n : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_of_nonneg (by positivity)]
    have hprod : ‖((2 : ℝ) ^ n : ℂ) • (ρ n g (v n) - v n)‖ ≤ (1 / 2 : ℝ) ^ n := by
      rw [norm_smul, h2c]
      calc (2 : ℝ) ^ n * ‖ρ n g (v n) - v n‖
          ≤ (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n := mul_le_mul_of_nonneg_left hlt.le (by positivity)
        _ = (2 * (1 / 4 : ℝ)) ^ n := (mul_pow _ _ _).symm
        _ = (1 / 2 : ℝ) ^ n := by norm_num
    have hsq : ‖((2 : ℝ) ^ n : ℂ) • (ρ n g (v n) - v n)‖ ^ (2 : ℝ) ≤ ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hprod (by norm_num)
    have heq2 : ((1 / 2 : ℝ) ^ n) ^ (2 : ℝ) = (1 / 4 : ℝ) ^ n := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    linarith
  let b : L → E_tot := fun g => ⟨fun n => ((2 : ℝ) ^ n : ℂ) • (ρ n g (v n) - v n), hb_mem g⟩
  have hb_coc : ∀ g h : L, b (g * h) = b g + ρ_tot g (b h) := by
    intro g h
    ext n
    change ((2 : ℝ) ^ n : ℂ) • (ρ n (g * h) (v n) - v n) =
      ((2 : ℝ) ^ n : ℂ) • (ρ n g (v n) - v n) +
        ρ n g (((2 : ℝ) ^ n : ℂ) • (ρ n h (v n) - v n))
    rw [map_smul, map_sub, map_mul]
    change ((2 : ℝ) ^ n : ℂ) • (ρ n g (ρ n h (v n)) - v n) =
      ((2 : ℝ) ^ n : ℂ) • (ρ n g (v n) - v n) +
        ((2 : ℝ) ^ n : ℂ) • (ρ n g (ρ n h (v n)) - ρ n g (v n))
    rw [← smul_add]
    congr 1
    abel
  obtain ⟨w, hw⟩ := hFH E_tot ρ_tot b hb_coc
  -- 对每个 n，w n - 2^n • v n 是 L-不变向量，从而必为 0，与 w ∈ lp E 2 矛盾
  have hw_eq : ∀ n : ℕ, w n = ((2 : ℝ) ^ n : ℂ) • v n := by
    intro n
    have hinv : ∀ g : L, ρ n g (w n - ((2 : ℝ) ^ n : ℂ) • v n) = w n - ((2 : ℝ) ^ n : ℂ) • v n := by
      intro g
      have hg := congrFun (congrArg Subtype.val (hw g)) n
      change ((2 : ℝ) ^ n : ℂ) • (ρ n g (v n) - v n) = ρ n g (w n) - w n at hg
      rw [map_sub, map_smul]
      rw [smul_sub] at hg
      calc ρ n g (w n) - ((2 : ℝ) ^ n : ℂ) • ρ n g (v n)
          = (w n + ((2 : ℝ) ^ n : ℂ) • ρ n g (v n) - ((2 : ℝ) ^ n : ℂ) • v n) -
              ((2 : ℝ) ^ n : ℂ) • ρ n g (v n) := by
            congr 1
            exact eq_add_of_sub_eq' hg.symm |> fun h => by
              calc ρ n g (w n) = w n + (((2 : ℝ) ^ n : ℂ) • ρ n g (v n) - ((2 : ℝ) ^ n : ℂ) • v n) := h
                _ = w n + ((2 : ℝ) ^ n : ℂ) • ρ n g (v n) - ((2 : ℝ) ^ n : ℂ) • v n := by abel
        _ = w n - ((2 : ℝ) ^ n : ℂ) • v n := by abel
    exact sub_eq_zero.mp (hfix n (w n - ((2 : ℝ) ^ n : ℂ) • v n) hinv)
  -- w ∈ lp E 2 推出 ‖w n‖ → 0，但 ‖w n‖ = 2^n ≥ 1，矛盾
  have hsum_w := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp w.2
  have htend0 : Tendsto (fun n : ℕ => ‖w n‖ ^ (2 : ENNReal).toReal) atTop (𝓝 0) :=
    hsum_w.tendsto_atTop_zero
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ ‖w n‖ ^ (2 : ENNReal).toReal := by
    intro n
    have h2c : ‖((2 : ℝ) ^ n : ℂ)‖ = (2 : ℝ) ^ n := by
      have hcast : ((2 : ℝ) ^ n : ℂ) = (((2 : ℝ) ^ n : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_of_nonneg (by positivity)]
    rw [hw_eq n, norm_smul, hv_norm n, mul_one, h2c]
    simp only [ENNReal.toReal_ofNat]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    exact Real.one_le_rpow h1 (by norm_num)
  have hcontra : (1 : ℝ) ≤ 0 := ge_of_tendsto htend0 (Eventually.of_forall hge1)
  linarith

/- ### 模块 2：自伴算子范数界与对称平均算子 `S_F` 的严格谱隙 -/

/-- 自伴算子的数值半径控制算子范数：若 `A^* = A` 且 `∀ v, |Re ⟨A v, v⟩| ≤ c ‖v‖^2`，则 `‖A‖ ≤ c` -/
private lemma selfAdjoint_opNorm_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (A : E →L[ℂ] E) (hsa : ContinuousLinearMap.adjoint A = A)
    {c : ℝ} (hc : 0 ≤ c) (hnum : ∀ v : E, |RCLike.re (inner ℂ (A v) v)| ≤ c * ‖v‖ ^ 2) :
    ‖A‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound A hc fun x => ?_
  by_cases hAx : A x = 0
  · rw [hAx, norm_zero]; positivity
  by_cases hx : x = 0
  · rw [hx, map_zero, norm_zero, mul_zero]
  have hAx_pos : 0 < ‖A x‖ := norm_pos_iff.mpr hAx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  -- 令 t := √(‖A x‖ / ‖x‖) > 0，对 u = t • x, w = t⁻¹ • A x 使用极化恒等式
  set t : ℝ := Real.sqrt (‖A x‖ / ‖x‖) with ht_def
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hAx_pos hx_pos)
  have ht_sq : t ^ 2 = ‖A x‖ / ‖x‖ := Real.sq_sqrt (div_pos hAx_pos hx_pos).le
  set u : E := (t : ℂ) • x
  set w : E := ((t⁻¹ : ℝ) : ℂ) • A x
  have hpol : 4 * RCLike.re (inner ℂ (A u) w) =
      RCLike.re (inner ℂ (A (u + w)) (u + w)) - RCLike.re (inner ℂ (A (u - w)) (u - w)) := by
    have hsym : RCLike.re (inner ℂ (A u) w) = RCLike.re (inner ℂ (A w) u) := by
      have h1 : inner ℂ (A u) w = inner ℂ u (A w) := by
        calc inner ℂ (A u) w = inner ℂ u (ContinuousLinearMap.adjoint A w) :=
              (ContinuousLinearMap.adjoint_inner_right A u w).symm
          _ = inner ℂ u (A w) := by rw [hsa]
      rw [h1, ← inner_conj_symm (A w) u]
      simpa using RCLike.conj_re (inner ℂ (A w) u)
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    linarith
  have hlhs : RCLike.re (inner ℂ (A u) w) = ‖A x‖ ^ 2 := by
    simp only [u, w, map_smul, inner_smul_left, inner_smul_right]
    have hmul : ((t⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (t : ℂ) = 1 := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne', Complex.ofReal_one]
    have hre : RCLike.re (((t⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (t : ℂ) * inner ℂ (A x) (A x))) =
        RCLike.re (inner ℂ (A x) (A x)) := by
      rw [← mul_assoc, hmul, one_mul]
    rw [hre, inner_self_eq_norm_sq]
  have h1 := (abs_le.mp (hnum (u + w))).2
  have h2 := (abs_le.mp (hnum (u - w))).1
  have hpara := parallelogram_law_with_norm ℂ u w
  have hu_norm : ‖u‖ ^ 2 = ‖A x‖ * ‖x‖ := by
    rw [norm_smul, Complex.norm_of_nonneg ht_pos.le, mul_pow, ht_sq]
    field_simp
  have hw_norm : ‖w‖ ^ 2 = ‖A x‖ * ‖x‖ := by
    rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr ht_pos.le), mul_pow, inv_pow, ht_sq]
    field_simp
  have h4 : 4 * ‖A x‖ ^ 2 ≤ 4 * c * (‖A x‖ * ‖x‖) := by
    have hsum : ‖u + w‖ ^ 2 + ‖u - w‖ ^ 2 = 4 * (‖A x‖ * ‖x‖) := by
      rw [hu_norm, hw_norm] at hpara
      linarith
    nlinarith [hpol, hlhs, h1, h2, hsum]
  nlinarith

/-- 由 Kazhdan 对导出对称平均算子 `S_F = (1/2)(I + T_F)` 在任意酉表示上的幂次收敛速率 -/
private lemma kazhdan_power_bounds {L : Type} [Group L]
    (F : Finset L) (ε : ℝ) (hε : 0 < ε) (hF_one : (1 : L) ∈ F) (hF_symm : ∀ a ∈ F, a⁻¹ ∈ F)
    (hKaz : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (ρ : L →* E ≃ₗᵢ[ℂ] E),
      (∀ v : E, (∀ a : L, ρ a v = v) → v = 0) →
      ∀ v : E, ∃ a ∈ F, ε * ‖v‖ ≤ ‖ρ a v - v‖) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
        (ρ : L →* E ≃ₗᵢ[ℂ] E),
        let T : E →L[ℂ] E := ((F.card : ℂ)⁻¹) • ∑ a ∈ F, (ρ a).toLinearIsometry.toContinuousLinearMap
        let S : E →L[ℂ] E := ((2 : ℂ)⁻¹) • (1 + T)
        (∀ m k : ℕ, ‖S ^ (m + k) - S ^ m‖ ≤ 2 * (1 - δ) ^ m) ∧
        (∀ a : L, ∀ m : ℕ, ‖(ρ a).toLinearIsometry.toContinuousLinearMap * S ^ m - S ^ m‖ ≤ 2 * (1 - δ) ^ m) ∧
        (∀ a : L, ∀ m : ℕ, ‖S ^ m * (ρ a).toLinearIsometry.toContinuousLinearMap - S ^ m‖ ≤ 2 * (1 - δ) ^ m) := by
  have hF_pos : (0 : ℝ) < F.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, hF_one⟩
  set δ : ℝ := min (1 / 2) (ε ^ 2 / (4 * (F.card : ℝ))) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_gap : δ ≤ ε ^ 2 / (4 * (F.card : ℝ)) := min_le_right _ _
  refine ⟨δ, hδ_pos, hδ_le_half, fun E _ _ _ ρ => ?_⟩
  let ρC : L → (E →L[ℂ] E) := fun a => (ρ a).toLinearIsometry.toContinuousLinearMap
  let T : E →L[ℂ] E := ((F.card : ℂ)⁻¹) • ∑ a ∈ F, ρC a
  let S : E →L[ℂ] E := ((2 : ℂ)⁻¹) • (1 + T)
  -- 验证 ρC a 的伴随是 ρC a⁻¹
  have hρC_adj : ∀ a : L, ContinuousLinearMap.adjoint (ρC a) = ρC a⁻¹ := by
    intro a
    ext v
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (ρ a w) v = inner ℂ w (ρ a⁻¹ v)
    have h1 := (ρ a).inner_map_map w (ρ a⁻¹ v)
    have h2 : ρ a (ρ a⁻¹ v) = v := by
      calc ρ a (ρ a⁻¹ v) = (ρ a * ρ a⁻¹) v := rfl
        _ = ρ (a * a⁻¹) v := by rw [← map_mul]
        _ = v := by simp
    rwa [h2] at h1
  -- 验证 T 和 S 是自伴算子
  have hT_adj : ContinuousLinearMap.adjoint T = T := by
    simp only [T, map_smulₛₗ, map_sum, hρC_adj]
    have hcard_conj : (starRingEnd ℂ) ((F.card : ℂ)⁻¹) = (F.card : ℂ)⁻¹ := by
      simp only [map_inv₀, map_natCast]
    rw [hcard_conj]
    congr 1
    exact Finset.sum_equiv (Equiv.inv L)
      (fun a => ⟨fun ha => hF_symm a ha, fun ha => inv_inv a ▸ hF_symm a⁻¹ ha⟩)
      (fun _ _ => rfl)
  have hS_adj : ContinuousLinearMap.adjoint S = S := by
    have h1 : ContinuousLinearMap.adjoint (1 : E →L[ℂ] E) = 1 := ContinuousLinearMap.adjoint_id
    simp only [S, map_smulₛₗ, map_add, h1, hT_adj]
    have h2c : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      simp only [map_inv₀, map_ofNat]
    rw [h2c]
  -- 验证 ‖T‖ ≤ 1
  have hT_norm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun v => ?_
    rw [one_mul]
    simp only [T, smul_apply, _root_.sum_apply]
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    calc (F.card : ℝ)⁻¹ * ‖∑ a ∈ F, ρC a v‖
        ≤ (F.card : ℝ)⁻¹ * ∑ a ∈ F, ‖ρC a v‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hF_pos.le)
      _ = (F.card : ℝ)⁻¹ * ∑ _a ∈ F, ‖v‖ := by
          congr 1; refine Finset.sum_congr rfl fun a _ => (ρ a).norm_map v
      _ = ‖v‖ := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hF_pos.ne']
  -- 定义不变子空间 Fix 及其正交补 K := Fixᗮ
  let Fix : Submodule ℂ E :=
    { carrier := {v : E | ∀ a : L, ρ a v = v}
      add_mem' := fun hx hy a => by rw [map_add, hx a, hy a]
      zero_mem' := fun a => map_zero _
      smul_mem' := fun c _ hx a => by rw [map_smul, hx a] }
  have hFix_closed : IsClosed (Fix : Set E) := by
    have heq : (Fix : Set E) = ⋂ a : L, {v : E | ρ a v = v} := by
      ext v; simp [Fix]
    rw [heq]
    exact isClosed_iInter fun a => isClosed_eq (ρ a).continuous continuous_id
  haveI : CompleteSpace Fix := hFix_closed.completeSpace_coe
  haveI : Fix.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Fix
  let K : Submodule ℂ E := Fixᗮ
  have hK_closed : IsClosed (K : Set E) := Submodule.isClosed_orthogonal Fix
  haveI : CompleteSpace K := hK_closed.completeSpace_coe
  -- 证明 ρ 保持 K 不变，且在 K 上无非零不变向量
  have hK_inv : ∀ (a : L) (v : E), v ∈ K → ρ a v ∈ K := by
    intro a v hv w hw
    have hwa : ρ a⁻¹ w = w := hw a⁻¹
    calc inner ℂ w (ρ a v) = inner ℂ (ρ a (ρ a⁻¹ w)) (ρ a v) := by
            have : ρ a (ρ a⁻¹ w) = w := by
              calc ρ a (ρ a⁻¹ w) = (ρ a * ρ a⁻¹) w := rfl
                _ = ρ (a * a⁻¹) w := by rw [← map_mul]
                _ = w := by simp
            rw [this]
      _ = inner ℂ (ρ a⁻¹ w) v := (ρ a).inner_map_map _ _
      _ = inner ℂ w v := by rw [hwa]
      _ = 0 := hv w hw
  let ρK : L →* K ≃ₗᵢ[ℂ] K :=
    { toFun := fun a =>
        { toFun := fun x => ⟨ρ a x.1, hK_inv a x.1 x.2⟩
          invFun := fun x => ⟨ρ a⁻¹ x.1, hK_inv a⁻¹ x.1 x.2⟩
          left_inv := fun x => by
            apply Subtype.ext
            calc ρ a⁻¹ (ρ a x.1) = (ρ a⁻¹ * ρ a) x.1 := rfl
              _ = ρ (a⁻¹ * a) x.1 := by rw [← map_mul]
              _ = x.1 := by simp
          right_inv := fun x => by
            apply Subtype.ext
            calc ρ a (ρ a⁻¹ x.1) = (ρ a * ρ a⁻¹) x.1 := rfl
              _ = ρ (a * a⁻¹) x.1 := by rw [← map_mul]
              _ = x.1 := by simp
          map_add' := fun x y => Subtype.ext (map_add (ρ a) x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul (ρ a) c x.1)
          norm_map' := fun x => (ρ a).norm_map x.1 }
      map_one' := by ext x; simp
      map_mul' := fun a b => by ext x; simp [map_mul] }
  have hK_nofix : ∀ x : K, (∀ a : L, ρK a x = x) → x = 0 := by
    intro x hx
    have hxFix : (x : E) ∈ Fix := fun a => congrArg Subtype.val (hx a)
    have h0 : inner ℂ (x : E) (x : E) = 0 := x.2 (x : E) hxFix
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  -- S 保持 K 不变，且在 K 上限制算子 S_K 满足 ‖S_K‖ ≤ 1 - δ
  have hS_invK : ∀ v ∈ K, S v ∈ K := by
    intro v hv
    have hTv : T v ∈ K := by
      simp only [T, smul_apply, _root_.sum_apply]
      refine Submodule.smul_mem K _ (Submodule.sum_mem K fun a _ => hK_inv a v hv)
    simp only [S, smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply]
    exact Submodule.smul_mem K _ (Submodule.add_mem K hv hTv)
  let SK : K →L[ℂ] K :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨S x.1, hS_invK x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (map_add S x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul S c x.1) }
      ‖S‖ (fun x => S.le_opNorm x.1)
  have hSK_adj : ContinuousLinearMap.adjoint SK = SK := by
    refine ContinuousLinearMap.ext fun x => ?_
    apply ext_inner_left ℂ
    intro y
    rw [ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ (S y.1) x.1 = inner ℂ y.1 (S x.1)
    rw [← ContinuousLinearMap.adjoint_inner_right, hS_adj]
  have hSK_norm : ‖SK‖ ≤ 1 - δ := by
    refine selfAdjoint_opNorm_le SK hSK_adj (by linarith) fun x => ?_
    -- 先证 0 ≤ Re ⟨S x, x⟩ ≤ (1 - δ) ‖x‖^2
    have hRe_T_abs : |RCLike.re (inner ℂ (T x.1) x.1)| ≤ ‖x.1‖ ^ 2 := by
      calc |RCLike.re (inner ℂ (T x.1) x.1)|
          ≤ ‖inner ℂ (T x.1) x.1‖ := Complex.abs_re_le_norm _
        _ ≤ ‖T x.1‖ * ‖x.1‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖x.1‖) * ‖x.1‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x.1) (norm_nonneg _)
        _ ≤ (1 * ‖x.1‖) * ‖x.1‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT_norm (norm_nonneg _)) (norm_nonneg _)
        _ = ‖x.1‖ ^ 2 := by ring
    -- 利用 Kazhdan 不等式估计 Re ⟨T x, x⟩ 上界
    obtain ⟨a₀, ha₀F, ha₀⟩ := hKaz K ρK hK_nofix x
    have hsum_ge : ε ^ 2 * ‖x.1‖ ^ 2 ≤ ∑ a ∈ F, ‖ρ a x.1 - x.1‖ ^ 2 := by
      have h1 : ε * ‖x.1‖ ≤ ‖ρ a₀ x.1 - x.1‖ := ha₀
      have hterm : ε ^ 2 * ‖x.1‖ ^ 2 ≤ ‖ρ a₀ x.1 - x.1‖ ^ 2 := by
        have hsq := mul_le_mul h1 h1 (mul_nonneg hε.le (norm_nonneg _)) (norm_nonneg _)
        linarith
      exact hterm.trans (Finset.single_le_sum (f := fun a => ‖ρ a x.1 - x.1‖ ^ 2) (fun a _ => sq_nonneg _) ha₀F)
    have hsum_exp : ∑ a ∈ F, ‖ρ a x.1 - x.1‖ ^ 2 =
        2 * (F.card : ℝ) * ‖x.1‖ ^ 2 - 2 * (F.card : ℝ) * RCLike.re (inner ℂ (T x.1) x.1) := by
      have hpt : ∀ a : L, ‖ρ a x.1 - x.1‖ ^ 2 = 2 * ‖x.1‖ ^ 2 - 2 * RCLike.re (inner ℂ (ρ a x.1) x.1) := by
        intro a
        rw [norm_sub_sq (𝕜 := ℂ), (ρ a).norm_map]
        ring
      have hT_inner : RCLike.re (inner ℂ (T x.1) x.1) =
          (F.card : ℝ)⁻¹ * ∑ a ∈ F, RCLike.re (inner ℂ (ρ a x.1) x.1) := by
        simp only [T, smul_apply, _root_.sum_apply, inner_smul_left, sum_inner]
        have hconj : (starRingEnd ℂ) ((F.card : ℂ)⁻¹) = (((F.card : ℝ)⁻¹ : ℝ) : ℂ) := by
          simp only [map_inv₀, map_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]
        rw [hconj]
        change ((((F.card : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i ∈ F, inner ℂ (ρC i x.1) x.1).re = _
        rw [Complex.re_ofReal_mul, Complex.re_sum]
        rfl
      calc ∑ a ∈ F, ‖ρ a x.1 - x.1‖ ^ 2
          = ∑ a ∈ F, (2 * ‖x.1‖ ^ 2 - 2 * RCLike.re (inner ℂ (ρ a x.1) x.1)) :=
            Finset.sum_congr rfl fun a _ => hpt a
        _ = (F.card : ℝ) * (2 * ‖x.1‖ ^ 2) - 2 * ∑ a ∈ F, RCLike.re (inner ℂ (ρ a x.1) x.1) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ = 2 * (F.card : ℝ) * ‖x.1‖ ^ 2 - 2 * (F.card : ℝ) * RCLike.re (inner ℂ (T x.1) x.1) := by
            rw [hT_inner]
            have hmul : 2 * (F.card : ℝ) * ((F.card : ℝ)⁻¹ * ∑ a ∈ F, RCLike.re (inner ℂ (ρ a x.1) x.1)) =
                2 * ∑ a ∈ F, RCLike.re (inner ℂ (ρ a x.1) x.1) := by
              rw [mul_assoc (2 : ℝ) (F.card : ℝ), ← mul_assoc (F.card : ℝ),
                mul_inv_cancel₀ hF_pos.ne', one_mul]
            rw [hmul]; ring
    have hRe_S : RCLike.re (inner ℂ (SK x) x) = (1 / 2 : ℝ) * (‖x.1‖ ^ 2 + RCLike.re (inner ℂ (T x.1) x.1)) := by
      change RCLike.re (inner ℂ (S x.1) x.1) = _
      simp only [S, smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
        inner_smul_left, inner_add_left]
      have hconj : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
        simp only [map_inv₀, map_ofNat, Complex.ofReal_inv, Complex.ofReal_ofNat]
      rw [hconj]
      change ((((2 : ℝ)⁻¹ : ℝ) : ℂ) * (inner ℂ x.1 x.1 + inner ℂ (T x.1) x.1)).re = _
      rw [Complex.re_ofReal_mul, Complex.add_re]
      have hself : (inner ℂ x.1 x.1).re = ‖x.1‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) x.1
      rw [hself]
      change (2 : ℝ)⁻¹ * (‖x.1‖ ^ 2 + RCLike.re (inner ℂ (T x.1) x.1)) = _
      ring
    have hS_nonneg : 0 ≤ RCLike.re (inner ℂ (SK x) x) := by
      have hlo := (abs_le.mp hRe_T_abs).1
      linarith
    have hS_upper : RCLike.re (inner ℂ (SK x) x) ≤ (1 - δ) * ‖x‖ ^ 2 := by
      set rt : ℝ := RCLike.re (inner ℂ (T x.1) x.1)
      set rs : ℝ := RCLike.re (inner ℂ (SK x) x)
      set nx2 : ℝ := ‖x.1‖ ^ 2
      set fcard : ℝ := (F.card : ℝ)
      have hT_le : rt ≤ (1 - ε ^ 2 / (2 * fcard)) * nx2 := by
        have h1 : 2 * fcard * rt ≤ (2 * fcard - ε ^ 2) * nx2 := by
          linarith [hsum_ge, hsum_exp]
        have h2F : (0 : ℝ) < 2 * fcard := mul_pos two_pos hF_pos
        have heq : (1 - ε ^ 2 / (2 * fcard)) * nx2 * (2 * fcard) = (2 * fcard - ε ^ 2) * nx2 := by
          have hc : ε ^ 2 / (2 * fcard) * (2 * fcard) = ε ^ 2 := div_mul_cancel₀ _ h2F.ne'
          calc (1 - ε ^ 2 / (2 * fcard)) * nx2 * (2 * fcard)
              = (2 * fcard - ε ^ 2 / (2 * fcard) * (2 * fcard)) * nx2 := by ring
            _ = (2 * fcard - ε ^ 2) * nx2 := by rw [hc]
        refine le_of_mul_le_mul_right ?_ h2F
        rw [heq]
        linarith
      have hgap : δ * nx2 ≤ (ε ^ 2 / (4 * fcard)) * nx2 :=
        mul_le_mul_of_nonneg_right hδ_le_gap (sq_nonneg _)
      have hhalf : (1 / 2 : ℝ) * (nx2 + (1 - ε ^ 2 / (2 * fcard)) * nx2) =
          (1 - ε ^ 2 / (4 * fcard)) * nx2 := by ring
      have hS_le1 : rs ≤ (1 / 2 : ℝ) * (nx2 + (1 - ε ^ 2 / (2 * fcard)) * nx2) := by
        rw [hRe_S]
        linarith
      have hS_le2 : rs ≤ (1 - δ) * nx2 := by
        rw [hhalf] at hS_le1
        linarith
      exact hS_le2
    rw [abs_of_nonneg hS_nonneg]
    exact hS_upper
  -- 利用正交分解 E = Fix ⊕ K 证明三个算子范数界
  have hS_fix : ∀ w ∈ Fix, S w = w := by
    intro w hw
    have hTw : T w = w := by
      simp only [T, smul_apply, _root_.sum_apply]
      have hsum : ∑ a ∈ F, ρC a w = ∑ _a ∈ F, w := Finset.sum_congr rfl fun a _ => hw a
      rw [hsum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast hF_pos.ne'), one_smul]
    simp only [S, smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, hTw]
    rw [← two_smul ℂ w, smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
  have hSm_fix : ∀ (m : ℕ) (w : E), w ∈ Fix → (S ^ m) w = w := by
    intro m w hw
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ContinuousLinearMap.mul_apply, hS_fix w hw, ih]
  have hSm_K : ∀ (m : ℕ) (x : K), ((S ^ m) x.1) = ((SK ^ m) x : E) := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ', ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih]
      rfl
  have hSm_K_norm : ∀ (m : ℕ) (x : K), ‖(S ^ m) x.1‖ ≤ (1 - δ) ^ m * ‖x.1‖ := by
    intro m x
    cases m with
    | zero => simp
    | succ m =>
      rw [hSm_K (m + 1) x]
      change ‖(SK ^ (m + 1)) x‖ ≤ (1 - δ) ^ (m + 1) * ‖x‖
      calc ‖(SK ^ (m + 1)) x‖ ≤ ‖SK ^ (m + 1)‖ * ‖x‖ := (SK ^ (m + 1)).le_opNorm x
        _ ≤ ‖SK‖ ^ (m + 1) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (norm_pow_le' SK (Nat.succ_pos m)) (norm_nonneg _)
        _ ≤ (1 - δ) ^ (m + 1) * ‖x‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg SK) hSK_norm (m + 1)) (norm_nonneg _)
  have hdecomp : ∀ v : E, ∃ (v₀ : Fix) (v₁ : K), v = (v₀ : E) + (v₁ : E) ∧ ‖(v₁ : E)‖ ≤ ‖v‖ := by
    intro v
    obtain ⟨u₀, hu₀, u₁, hu₁, hv_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := Fix) v
    let v₀ : Fix := ⟨u₀, hu₀⟩
    let v₁ : K := ⟨u₁, hu₁⟩
    have hv_eq' : v = (v₀ : E) + (v₁ : E) := hv_eq
    have horth : inner ℂ (v₀ : E) (v₁ : E) = 0 := v₁.2 v₀ v₀.2
    have hpyth : ‖v‖ ^ 2 = ‖(v₀ : E)‖ ^ 2 + ‖(v₁ : E)‖ ^ 2 := by
      rw [hv_eq', norm_add_sq (𝕜 := ℂ), horth, map_zero]
      ring
    refine ⟨v₀, v₁, hv_eq', ?_⟩
    nlinarith [norm_nonneg v, norm_nonneg (v₀ : E), norm_nonneg (v₁ : E), hpyth]
  have h1δ : 0 ≤ 1 - δ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro m k
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    obtain ⟨v₀, v₁, rfl, hv₁⟩ := hdecomp v
    change ‖(S ^ (m + k) - S ^ m) ((v₀ : E) + (v₁ : E))‖ ≤ _
    simp only [sub_apply, map_add, hSm_fix _ v₀ v₀.2, sub_self, zero_add]
    have h1 := hSm_K_norm (m + k) v₁
    have h2 := hSm_K_norm m v₁
    have hpow_le : (1 - δ) ^ (m + k) ≤ (1 - δ) ^ m := by
      rw [pow_add]
      have hle1 : (1 - δ) ^ k ≤ 1 := pow_le_one₀ h1δ (by linarith)
      nlinarith [pow_nonneg h1δ m]
    calc ‖(S ^ (m + k)) v₁ - (S ^ m) v₁‖
        ≤ ‖(S ^ (m + k)) v₁‖ + ‖(S ^ m) v₁‖ := norm_sub_le _ _
      _ ≤ (1 - δ) ^ (m + k) * ‖(v₁ : E)‖ + (1 - δ) ^ m * ‖(v₁ : E)‖ := add_le_add h1 h2
      _ ≤ (1 - δ) ^ m * ‖(v₁ : E)‖ + (1 - δ) ^ m * ‖(v₁ : E)‖ := by
          nlinarith [norm_nonneg (v₁ : E), hpow_le]
      _ = 2 * (1 - δ) ^ m * ‖(v₁ : E)‖ := by ring
      _ ≤ 2 * (1 - δ) ^ m * ‖(v₀ : E) + (v₁ : E)‖ :=
          mul_le_mul_of_nonneg_left hv₁ (by positivity)
  · intro a m
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    obtain ⟨v₀, v₁, rfl, hv₁⟩ := hdecomp v
    change ‖(ρC a * S ^ m - S ^ m) ((v₀ : E) + (v₁ : E))‖ ≤ _
    simp only [sub_apply, ContinuousLinearMap.mul_apply, map_add, hSm_fix _ v₀ v₀.2]
    have hρv₀ : ρC a v₀ = v₀ := v₀.2 a
    rw [hρv₀, sub_self, zero_add]
    calc ‖ρC a ((S ^ m) v₁) - (S ^ m) v₁‖
        ≤ ‖ρC a ((S ^ m) v₁)‖ + ‖(S ^ m) v₁‖ := norm_sub_le _ _
      _ = 2 * ‖(S ^ m) v₁‖ := by
          have hnorm : ‖ρC a ((S ^ m) v₁)‖ = ‖(S ^ m) v₁‖ := (ρ a).norm_map ((S ^ m) v₁)
          rw [hnorm]; ring
      _ ≤ 2 * ((1 - δ) ^ m * ‖(v₁ : E)‖) := by linarith [hSm_K_norm m v₁]
      _ ≤ 2 * (1 - δ) ^ m * ‖(v₀ : E) + (v₁ : E)‖ := by
          nlinarith [hv₁, pow_nonneg h1δ m]
  · intro a m
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    obtain ⟨v₀, v₁, rfl, hv₁⟩ := hdecomp v
    change ‖(S ^ m * ρC a - S ^ m) ((v₀ : E) + (v₁ : E))‖ ≤ _
    simp only [sub_apply, ContinuousLinearMap.mul_apply, map_add]
    have hρv₀ : ρC a v₀ = v₀ := v₀.2 a
    rw [hρv₀, hSm_fix _ v₀ v₀.2, sub_self, zero_add]
    let v₁' : K := ⟨ρ a v₁, hK_inv a v₁ v₁.2⟩
    have hv₁'_norm : ‖(v₁' : E)‖ = ‖(v₁ : E)‖ := (ρ a).norm_map v₁
    calc ‖(S ^ m) (ρC a v₁) - (S ^ m) v₁‖
        ≤ ‖(S ^ m) v₁'‖ + ‖(S ^ m) v₁‖ := norm_sub_le _ _
      _ ≤ (1 - δ) ^ m * ‖(v₁' : E)‖ + (1 - δ) ^ m * ‖(v₁ : E)‖ :=
          add_le_add (hSm_K_norm m v₁') (hSm_K_norm m v₁)
      _ = 2 * (1 - δ) ^ m * ‖(v₁ : E)‖ := by rw [hv₁'_norm]; ring
      _ ≤ 2 * (1 - δ) ^ m * ‖(v₀ : E) + (v₁ : E)‖ :=
          mul_le_mul_of_nonneg_left hv₁ (by positivity)

/- ### 模块 3：有限维矩阵 Hilbert 空间及其超滤子完备化 `UltraHilb` -/

/-- `n × n` 复矩阵上的未归一化 Hilbert-Schmidt 空间 -/
private abbrev MatHS (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n × Fin n)

/-- 将 `Matrix (Fin n) (Fin n) ℂ` 映入 `MatHS n` -/
private def matToHS {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : MatHS n :=
  WithLp.toLp 2 (fun p : Fin n × Fin n => A p.1 p.2)

/-- 将 `MatHS n` 还原为 `Matrix (Fin n) (Fin n) ℂ` -/
private def hsToMat {n : ℕ} (v : MatHS n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => v (i, j)

/-- 固定 `atTop` 下的一个超滤子 -/
private def ω : Ultrafilter ℕ :=
  Ultrafilter.of (atTop : Filter ℕ)

private lemma ω_le_atTop : (ω : Filter ℕ) ≤ atTop :=
  Ultrafilter.of_le atTop

/-- 有界复数列沿超滤子必收敛 -/
private lemma tendsto_ω_of_bdd_complex {f : ℕ → ℂ} (hbdd : ∃ C : ℝ, ∀ j, ‖f j‖ ≤ C) :
    Tendsto f ω (𝓝 ((ω : Filter ℕ).limUnder f)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hmem : ∀ j, f j ∈ Metric.closedBall (0 : ℂ) C := fun j => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hC j
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall 0 C
  obtain ⟨z, _, hz⟩ := hcomp.ultrafilter_le_nhds (ω.map f)
    (Filter.le_principal_iff.mpr (by
      change {j | f j ∈ Metric.closedBall (0 : ℂ) C} ∈ (ω : Filter ℕ)
      exact Filter.univ_mem' hmem))
  have ht : Tendsto f ω (𝓝 z) := hz
  rwa [ht.limUnder_eq]

/-- 有界实数列沿超滤子必收敛 -/
private lemma tendsto_ω_of_bdd_real {f : ℕ → ℝ} (hbdd : ∃ C : ℝ, ∀ j, |f j| ≤ C) :
    Tendsto f ω (𝓝 ((ω : Filter ℕ).limUnder f)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hmem : ∀ j, f j ∈ Metric.closedBall (0 : ℝ) C := fun j => by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hC j
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ) C) := isCompact_closedBall 0 C
  obtain ⟨z, _, hz⟩ := hcomp.ultrafilter_le_nhds (ω.map f)
    (Filter.le_principal_iff.mpr (by
      change {j | f j ∈ Metric.closedBall (0 : ℝ) C} ∈ (ω : Filter ℕ)
      exact Filter.univ_mem' hmem))
  have ht : Tendsto f ω (𝓝 z) := hz
  rwa [ht.limUnder_eq]

/-- 有界向量序列，赋予超滤子预内积结构 -/
private structure BddVec (r : ℕ → ℕ) where
  val : ∀ j : ℕ, MatHS (r j)
  bdd : ∃ C : ℝ, ∀ j : ℕ, ‖val j‖ ≤ C

namespace BddVec

variable {r : ℕ → ℕ}

private lemma ext {u v : BddVec r} (h : ∀ j, u.val j = v.val j) : u = v := by
  cases u; cases v; simp only [mk.injEq]; funext j; exact h j

private def vZero : BddVec r := ⟨fun _ => 0, ⟨0, fun _ => by simp⟩⟩
private def vAdd (u v : BddVec r) : BddVec r :=
  ⟨fun j => u.val j + v.val j, by
    obtain ⟨Cu, hCu⟩ := u.bdd; obtain ⟨Cv, hCv⟩ := v.bdd
    exact ⟨Cu + Cv, fun j => (norm_add_le _ _).trans (add_le_add (hCu j) (hCv j))⟩⟩
private def vNeg (u : BddVec r) : BddVec r :=
  ⟨fun j => -u.val j, by obtain ⟨Cu, hCu⟩ := u.bdd; exact ⟨Cu, fun j => by simpa using hCu j⟩⟩

private instance : AddCommGroup (BddVec r) where
  add := vAdd
  add_assoc u v w := ext fun j => add_assoc _ _ _
  zero := vZero
  zero_add u := ext fun j => zero_add _
  add_zero u := ext fun j => add_zero _
  nsmul := @nsmulRec (BddVec r) ⟨vZero⟩ ⟨vAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm u v := ext fun j => add_comm _ _
  neg := vNeg
  zsmul := @zsmulRec (BddVec r) ⟨vZero⟩ ⟨vAdd⟩ ⟨vNeg⟩ (@nsmulRec (BddVec r) ⟨vZero⟩ ⟨vAdd⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel u := ext fun j => neg_add_cancel _

private instance : Module ℂ (BddVec r) where
  smul c u := ⟨fun j => c • u.val j, by
    obtain ⟨Cu, hCu⟩ := u.bdd
    exact ⟨‖c‖ * max Cu 0, fun j => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hCu j).trans (le_max_left _ _)) (norm_nonneg c)⟩⟩
  one_smul u := ext fun j => one_smul ℂ _
  mul_smul c d u := ext fun j => mul_smul c d _
  smul_zero c := ext fun j => smul_zero c
  smul_add c u v := ext fun j => smul_add c _ _
  add_smul c d u := ext fun j => add_smul c d _
  zero_smul u := ext fun j => zero_smul ℂ _

private lemma inner_bdd (u v : BddVec r) :
    ∃ C : ℝ, ∀ j : ℕ, ‖inner ℂ (u.val j) (v.val j)‖ ≤ C := by
  obtain ⟨Cu, hCu⟩ := u.bdd; obtain ⟨Cv, hCv⟩ := v.bdd
  refine ⟨max Cu 0 * max Cv 0, fun j => ?_⟩
  calc ‖inner ℂ (u.val j) (v.val j)‖ ≤ ‖u.val j‖ * ‖v.val j‖ := norm_inner_le_norm _ _
    _ ≤ max Cu 0 * max Cv 0 := mul_le_mul ((hCu j).trans (le_max_left _ _))
        ((hCv j).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

private def uCore (r : ℕ → ℕ) : PreInnerProductSpace.Core ℂ (BddVec r) where
  inner u v := (ω : Filter ℕ).limUnder (fun j => inner ℂ (u.val j) (v.val j))
  conj_inner_symm u v := by
    have ht := tendsto_ω_of_bdd_complex (inner_bdd v u)
    have hconj : Tendsto (fun j => (starRingEnd ℂ) (inner ℂ (v.val j) (u.val j))) ω
        (𝓝 ((starRingEnd ℂ) ((ω : Filter ℕ).limUnder (fun j => inner ℂ (v.val j) (u.val j))))) :=
      (Complex.continuous_conj.continuousAt.tendsto).comp ht
    have heq : (fun j => (starRingEnd ℂ) (inner ℂ (v.val j) (u.val j))) =
        fun j => inner ℂ (u.val j) (v.val j) := by
      ext j; exact inner_conj_symm _ _
    rw [heq] at hconj
    exact hconj.limUnder_eq.symm
  re_inner_nonneg u := by
    have ht := tendsto_ω_of_bdd_complex (inner_bdd u u)
    have hre := (Complex.continuous_re.continuousAt.tendsto).comp ht
    exact ge_of_tendsto hre (Eventually.of_forall fun j => inner_self_nonneg (𝕜 := ℂ) (x := u.val j))
  add_left u v w := by
    have h1 := tendsto_ω_of_bdd_complex (inner_bdd u w)
    have h2 := tendsto_ω_of_bdd_complex (inner_bdd v w)
    have hadd := h1.add h2
    have heq : (fun j => inner ℂ (u.val j) (w.val j) + inner ℂ (v.val j) (w.val j)) =
        fun j => inner ℂ ((u + v).val j) (w.val j) := by
      ext j; exact (inner_add_left _ _ _).symm
    rw [heq] at hadd
    exact hadd.limUnder_eq
  smul_left u v c := by
    have h1 := tendsto_ω_of_bdd_complex (inner_bdd u v)
    have hsm := h1.const_mul ((starRingEnd ℂ) c)
    have heq : (fun j => (starRingEnd ℂ) c * inner ℂ (u.val j) (v.val j)) =
        fun j => inner ℂ ((c • u).val j) (v.val j) := by
      ext j; exact (inner_smul_left _ _ _).symm
    rw [heq] at hsm
    exact hsm.limUnder_eq

private instance : SeminormedAddCommGroup (BddVec r) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ (BddVec r) _ _ _ (uCore r)

private instance : InnerProductSpace ℂ (BddVec r) :=
  InnerProductSpace.ofCore (uCore r)

private lemma norm_eq_limUnder (u : BddVec r) :
    ‖u‖ = (ω : Filter ℕ).limUnder (fun j => ‖u.val j‖) := by
  have hbdd_r : ∃ C : ℝ, ∀ j, |‖u.val j‖| ≤ C := by
    obtain ⟨C, hC⟩ := u.bdd
    exact ⟨max C 0, fun j => by rw [abs_of_nonneg (norm_nonneg _)]; exact (hC j).trans (le_max_left _ _)⟩
  have ht_r := tendsto_ω_of_bdd_real hbdd_r
  have ht_sq : Tendsto (fun j => ‖u.val j‖ ^ 2) ω (𝓝 (((ω : Filter ℕ).limUnder (fun j => ‖u.val j‖)) ^ 2)) :=
    (continuous_pow 2).continuousAt.tendsto.comp ht_r
  have ht_c : Tendsto (fun j => (inner ℂ (u.val j) (u.val j)).re) ω
      (𝓝 ((inner ℂ u u).re)) :=
    (Complex.continuous_re.continuousAt.tendsto).comp (tendsto_ω_of_bdd_complex (inner_bdd u u))
  have heq : (fun j => (inner ℂ (u.val j) (u.val j)).re) = fun j => ‖u.val j‖ ^ 2 := by
    ext j; exact inner_self_eq_norm_sq (𝕜 := ℂ) (u.val j)
  rw [heq] at ht_c
  have hsq_eq : (inner ℂ u u).re = ((ω : Filter ℕ).limUnder (fun j => ‖u.val j‖)) ^ 2 :=
    tendsto_nhds_unique ht_c ht_sq
  have hlim_nonneg : 0 ≤ (ω : Filter ℕ).limUnder (fun j => ‖u.val j‖) :=
    ge_of_tendsto ht_r (Eventually.of_forall fun j => norm_nonneg _)
  have hnorm_sq : ‖u‖ ^ 2 = ((ω : Filter ℕ).limUnder (fun j => ‖u.val j‖)) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) u]; exact hsq_eq
  nlinarith [norm_nonneg u, hlim_nonneg]

end BddVec

/-- 超滤子完备化得到的 Hilbert 空间 -/
private abbrev UltraHilb (r : ℕ → ℕ) : Type :=
  UniformSpace.Completion (BddVec r)

/- ### 模块 4：有限维算子序列的直接有限 Banach 环 `OpQuot` 与共轭作用 `adOp` -/

/-- 第 `j` 个矩阵 Hilbert 空间上的有界线性算子 -/
private abbrev HOp (d : ℕ → ℕ) (j : ℕ) : Type :=
  MatHS (d j) →L[ℂ] MatHS (d j)

/-- 有界算子序列 -/
private structure BddOp (d : ℕ → ℕ) where
  val : ∀ j : ℕ, HOp d j
  bdd : ∃ C : ℝ, ∀ j : ℕ, ‖val j‖ ≤ C

namespace BddOp

variable {d : ℕ → ℕ}

private lemma ext {f g : BddOp d} (h : ∀ j, f.val j = g.val j) : f = g := by
  cases f; cases g; simp only [mk.injEq]; funext j; exact h j

private def zero : BddOp d := ⟨fun _ => 0, ⟨0, fun _ => by simp⟩⟩
private def one : BddOp d := ⟨fun _ => 1, ⟨1, fun _ => ContinuousLinearMap.norm_id_le⟩⟩
private def add (f g : BddOp d) : BddOp d :=
  ⟨fun j => f.val j + g.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd; obtain ⟨Cg, hCg⟩ := g.bdd
    exact ⟨Cf + Cg, fun j => (norm_add_le _ _).trans (add_le_add (hCf j) (hCg j))⟩⟩
private def neg (f : BddOp d) : BddOp d :=
  ⟨fun j => -f.val j, by obtain ⟨Cf, hCf⟩ := f.bdd; exact ⟨Cf, fun j => by simpa using hCf j⟩⟩
private def sub (f g : BddOp d) : BddOp d :=
  ⟨fun j => f.val j - g.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd; obtain ⟨Cg, hCg⟩ := g.bdd
    exact ⟨Cf + Cg, fun j => (norm_sub_le _ _).trans (add_le_add (hCf j) (hCg j))⟩⟩
private def mul (f g : BddOp d) : BddOp d :=
  ⟨fun j => f.val j * g.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd; obtain ⟨Cg, hCg⟩ := g.bdd
    refine ⟨max Cf 0 * max Cg 0, fun j => ?_⟩
    exact (norm_mul_le _ _).trans (mul_le_mul ((hCf j).trans (le_max_left _ _))
      ((hCg j).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))⟩
private def smul (c : ℂ) (f : BddOp d) : BddOp d :=
  ⟨fun j => c • f.val j, by
    obtain ⟨Cf, hCf⟩ := f.bdd
    exact ⟨‖c‖ * max Cf 0, fun j => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hCf j).trans (le_max_left _ _)) (norm_nonneg c)⟩⟩

private instance : Zero (BddOp d) := ⟨zero⟩
private instance : One (BddOp d) := ⟨one⟩
private instance : Add (BddOp d) := ⟨add⟩
private instance : Neg (BddOp d) := ⟨neg⟩
private instance : Sub (BddOp d) := ⟨sub⟩
private instance : Mul (BddOp d) := ⟨mul⟩
private instance : SMul ℂ (BddOp d) := ⟨smul⟩

@[simp] private lemma zero_val (j : ℕ) : (0 : BddOp d).val j = 0 := rfl
@[simp] private lemma one_val (j : ℕ) : (1 : BddOp d).val j = 1 := rfl
@[simp] private lemma add_val (f g : BddOp d) (j : ℕ) : (f + g).val j = f.val j + g.val j := rfl
@[simp] private lemma neg_val (f : BddOp d) (j : ℕ) : (-f).val j = -f.val j := rfl
@[simp] private lemma sub_val (f g : BddOp d) (j : ℕ) : (f - g).val j = f.val j - g.val j := rfl
@[simp] private lemma mul_val (f g : BddOp d) (j : ℕ) : (f * g).val j = f.val j * g.val j := rfl
@[simp] private lemma smul_val (c : ℂ) (f : BddOp d) (j : ℕ) : (c • f).val j = c • f.val j := rfl

private def rel (f g : BddOp d) : Prop :=
  Tendsto (fun j => ‖f.val j - g.val j‖) atTop (𝓝 0)

private lemma rel_refl (f : BddOp d) : rel f f := by simp [rel]

private lemma rel_symm {f g : BddOp d} (h : rel f g) : rel g f := by
  unfold rel at h ⊢
  convert h using 1; ext j; exact norm_sub_rev (g.val j) (f.val j)

private lemma rel_trans {f g k : BddOp d} (h1 : rel f g) (h2 : rel g k) : rel f k := by
  unfold rel at h1 h2 ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using h1.add h2)
  simpa [sub_add_sub_cancel] using norm_add_le (f.val j - g.val j) (g.val j - k.val j)

private def opSetoid (d : ℕ → ℕ) : Setoid (BddOp d) where
  r := rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

private def opNorm (f : BddOp d) : ℝ :=
  limsup (fun j => ‖f.val j‖) atTop

private lemma isBoundedUnder_norm (f : BddOp d) :
    IsBoundedUnder (· ≤ ·) atTop (fun j => ‖f.val j‖) := by
  obtain ⟨C, hC⟩ := f.bdd
  exact ⟨C, eventually_map.mpr (Eventually.of_forall hC)⟩

private lemma isCoboundedUnder_norm (f : BddOp d) :
    IsCoboundedUnder (· ≤ ·) atTop (fun j => ‖f.val j‖) :=
  isCoboundedUnder_le_of_le atTop (fun _ => norm_nonneg _)

private lemma opNorm_nonneg (f : BddOp d) : 0 ≤ opNorm f :=
  le_limsup_of_le (isBoundedUnder_norm f) (fun _ hb => by
    obtain ⟨_, hj⟩ := hb.exists; exact (norm_nonneg _).trans hj)

private lemma opNorm_le_of_eventually {f : BddOp d} {C : ℝ}
    (h : ∀ᶠ j in atTop, ‖f.val j‖ ≤ C) : opNorm f ≤ C :=
  limsup_le_of_le (isCoboundedUnder_norm f) h

private lemma eventually_lt_of_opNorm_lt {f : BddOp d} {C : ℝ}
    (h : opNorm f < C) : ∀ᶠ j in atTop, ‖f.val j‖ < C :=
  eventually_lt_of_limsup_lt h (isBoundedUnder_norm f)

private lemma opNorm_eq_zero_iff (f : BddOp d) :
    opNorm f = 0 ↔ Tendsto (fun j => ‖f.val j‖) atTop (𝓝 0) := by
  constructor
  · intro h0
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_opNorm_lt (by linarith))
    refine ⟨N, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hN j hj
  · intro ht; exact ht.limsup_eq

private lemma opNorm_zero : opNorm (0 : BddOp d) = 0 :=
  (opNorm_eq_zero_iff 0).mpr (by simp)

private lemma opNorm_neg (f : BddOp d) : opNorm (-f) = opNorm f := by simp [opNorm]

private lemma opNorm_add_le (f g : BddOp d) : opNorm (f + g) ≤ opNorm f + opNorm g := by
  apply le_of_forall_pos_le_add; intro ε hε
  have hf := eventually_lt_of_opNorm_lt (lt_add_of_pos_right (opNorm f) (half_pos hε))
  have hg := eventually_lt_of_opNorm_lt (lt_add_of_pos_right (opNorm g) (half_pos hε))
  refine opNorm_le_of_eventually ?_
  filter_upwards [hf, hg] with j hfj hgj
  calc ‖f.val j + g.val j‖ ≤ ‖f.val j‖ + ‖g.val j‖ := norm_add_le _ _
    _ ≤ (opNorm f + ε / 2) + (opNorm g + ε / 2) := add_le_add hfj.le hgj.le
    _ = opNorm f + opNorm g + ε := by ring

private lemma opNorm_mul_le (f g : BddOp d) : opNorm (f * g) ≤ opNorm f * opNorm g := by
  apply le_of_forall_pos_le_add; intro ε hε
  have hf0 := opNorm_nonneg f; have hg0 := opNorm_nonneg g
  have hM : 0 < opNorm f + opNorm g + 1 := by linarith
  set δ := min 1 (ε / (opNorm f + opNorm g + 1))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hM)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ ε / (opNorm f + opNorm g + 1) := min_le_right _ _
  have hf := eventually_lt_of_opNorm_lt (lt_add_of_pos_right (opNorm f) hδ_pos)
  have hg := eventually_lt_of_opNorm_lt (lt_add_of_pos_right (opNorm g) hδ_pos)
  refine opNorm_le_of_eventually ?_
  filter_upwards [hf, hg] with j hfj hgj
  change ‖f.val j * g.val j‖ ≤ opNorm f * opNorm g + ε
  have h1 : ‖f.val j * g.val j‖ ≤ (opNorm f + δ) * (opNorm g + δ) :=
    (norm_mul_le _ _).trans (mul_le_mul hfj.le hgj.le (norm_nonneg _) (by linarith))
  have h2 : δ * δ ≤ δ := by nlinarith
  have h3 : δ * (opNorm f + opNorm g + 1) ≤ ε := (le_div_iff₀ hM).mp hδ_le
  nlinarith

private lemma opNorm_smul_le (c : ℂ) (f : BddOp d) : opNorm (c • f) ≤ ‖c‖ * opNorm f := by
  apply le_of_forall_pos_le_add; intro ε hε
  by_cases hc : ‖c‖ = 0
  · have hc0 : c = 0 := norm_eq_zero.mp hc; subst hc0
    have h0 : opNorm ((0 : ℂ) • f) = 0 := by
      refine (opNorm_eq_zero_iff _).mpr ?_
      have hfn : (fun j => ‖((0 : ℂ) • f).val j‖) = fun _ => (0 : ℝ) := by
        ext j; change ‖(0 : ℂ) • f.val j‖ = 0; rw [zero_smul ℂ (f.val j), norm_zero]
      rw [hfn]; exact tendsto_const_nhds
    rw [hc, zero_mul, zero_add, h0]; exact hε.le
  · have hc_pos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc)
    have hf := eventually_lt_of_opNorm_lt (lt_add_of_pos_right (opNorm f) (div_pos hε hc_pos))
    refine opNorm_le_of_eventually ?_
    filter_upwards [hf] with j hfj
    calc ‖c • f.val j‖ = ‖c‖ * ‖f.val j‖ := norm_smul c (f.val j)
      _ ≤ ‖c‖ * (opNorm f + ε / ‖c‖) := mul_le_mul_of_nonneg_left hfj.le hc_pos.le
      _ = ‖c‖ * opNorm f + ε := by field_simp

private lemma opNorm_congr {f g : BddOp d} (h : rel f g) : opNorm f = opNorm g := by
  have hfg : opNorm (f - g) = 0 := (opNorm_eq_zero_iff (f - g)).mpr h
  have hgf : opNorm (g - f) = 0 := (opNorm_eq_zero_iff (g - f)).mpr (rel_symm h)
  have h1 : opNorm f ≤ opNorm g := by
    have heq : f = g + (f - g) := ext fun j => by simp
    calc opNorm f = opNorm (g + (f - g)) := by rw [← heq]
      _ ≤ opNorm g + opNorm (f - g) := opNorm_add_le g (f - g)
      _ = opNorm g := by rw [hfg, add_zero]
  have h2 : opNorm g ≤ opNorm f := by
    have heq : g = f + (g - f) := ext fun j => by simp
    calc opNorm g = opNorm (f + (g - f)) := by rw [← heq]
      _ ≤ opNorm f + opNorm (g - f) := opNorm_add_le f (g - f)
      _ = opNorm f := by rw [hgf, add_zero]
  exact le_antisymm h1 h2

private lemma rel_add {f₁ f₂ g₁ g₂ : BddOp d} (hf : rel f₁ f₂) (hg : rel g₁ g₂) :
    rel (f₁ + g₁) (f₂ + g₂) := by
  unfold rel at hf hg ⊢
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using hf.add hg)
  have heq : (f₁ + g₁).val j - (f₂ + g₂).val j = (f₁.val j - f₂.val j) + (g₁.val j - g₂.val j) := by
    simp [sub_eq_add_neg]; abel
  rw [heq]; exact norm_add_le _ _

private lemma rel_neg {f₁ f₂ : BddOp d} (hf : rel f₁ f₂) : rel (-f₁) (-f₂) := by
  unfold rel at hf ⊢
  convert hf using 1; ext j
  change ‖-f₁.val j - -f₂.val j‖ = ‖f₁.val j - f₂.val j‖
  rw [sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]

private lemma rel_mul {f₁ f₂ g₁ g₂ : BddOp d} (hf : rel f₁ f₂) (hg : rel g₁ g₂) :
    rel (f₁ * g₁) (f₂ * g₂) := by
  obtain ⟨Cf, hCf⟩ := f₁.bdd; obtain ⟨Cg, hCg⟩ := g₂.bdd
  have hCf' : ∀ j, ‖f₁.val j‖ ≤ max Cf 0 := fun j => (hCf j).trans (le_max_left _ _)
  have hCg' : ∀ j, ‖g₂.val j‖ ≤ max Cg 0 := fun j => (hCg j).trans (le_max_left _ _)
  have hlim : Tendsto (fun j => max Cf 0 * ‖g₁.val j - g₂.val j‖ + ‖f₁.val j - f₂.val j‖ * max Cg 0)
      atTop (𝓝 0) := by simpa using (hg.const_mul (max Cf 0)).add (hf.mul_const (max Cg 0))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
  have heq : f₁.val j * g₁.val j - f₂.val j * g₂.val j =
      f₁.val j * (g₁.val j - g₂.val j) + (f₁.val j - f₂.val j) * g₂.val j := by
    simp [mul_sub, sub_mul]
  rw [mul_val, mul_val, heq]
  calc ‖f₁.val j * (g₁.val j - g₂.val j) + (f₁.val j - f₂.val j) * g₂.val j‖
      ≤ ‖f₁.val j * (g₁.val j - g₂.val j)‖ + ‖(f₁.val j - f₂.val j) * g₂.val j‖ := norm_add_le _ _
    _ ≤ ‖f₁.val j‖ * ‖g₁.val j - g₂.val j‖ + ‖f₁.val j - f₂.val j‖ * ‖g₂.val j‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ max Cf 0 * ‖g₁.val j - g₂.val j‖ + ‖f₁.val j - f₂.val j‖ * max Cg 0 :=
        add_le_add (mul_le_mul_of_nonneg_right (hCf' j) (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (hCg' j) (norm_nonneg _))

private lemma rel_smul (c : ℂ) {f₁ f₂ : BddOp d} (hf : rel f₁ f₂) : rel (c • f₁) (c • f₂) := by
  unfold rel at hf ⊢
  convert (by simpa using hf.const_mul ‖c‖) using 1
  ext j
  change ‖c • f₁.val j - c • f₂.val j‖ = ‖c‖ * ‖f₁.val j - f₂.val j‖
  rw [← smul_sub c (f₁.val j) (f₂.val j), norm_smul]

end BddOp

/-- 算子序列商 Banach 环 -/
private structure OpQuot (d : ℕ → ℕ) where
  ofQuot :: toQuot : Quotient (BddOp.opSetoid d)

namespace OpQuot

variable {d : ℕ → ℕ}

private def mk (f : BddOp d) : OpQuot d :=
  ofQuot (Quotient.mk (BddOp.opSetoid d) f)

private lemma ind {motive : OpQuot d → Prop} (h : ∀ f, motive (mk f)) (a : OpQuot d) : motive a := by
  cases a with | ofQuot q => induction q using Quotient.ind with | _ f => exact h f

private lemma sound {f g : BddOp d} (h : BddOp.rel f g) : mk f = mk g :=
  congrArg ofQuot (Quotient.sound h)

private lemma exact {f g : BddOp d} (h : mk f = mk g) : BddOp.rel f g :=
  Quotient.exact (congrArg OpQuot.toQuot h)

private lemma exists_rep (a : OpQuot d) : ∃ f : BddOp d, mk f = a := by
  cases a with | ofQuot q => obtain ⟨f, rfl⟩ := Quotient.exists_rep q; exact ⟨f, rfl⟩

private def qZero : OpQuot d := mk 0
private def qOne : OpQuot d := mk 1
private def qAdd (a b : OpQuot d) : OpQuot d :=
  ofQuot (Quotient.lift₂ (fun f g => Quotient.mk (BddOp.opSetoid d) (f + g))
    (fun _ _ _ _ hf hg => Quotient.sound (BddOp.rel_add hf hg)) a.toQuot b.toQuot)
private def qNeg (a : OpQuot d) : OpQuot d :=
  ofQuot (Quotient.lift (fun f => Quotient.mk (BddOp.opSetoid d) (-f))
    (fun _ _ hf => Quotient.sound (BddOp.rel_neg hf)) a.toQuot)
private def qMul (a b : OpQuot d) : OpQuot d :=
  ofQuot (Quotient.lift₂ (fun f g => Quotient.mk (BddOp.opSetoid d) (f * g))
    (fun _ _ _ _ hf hg => Quotient.sound (BddOp.rel_mul hf hg)) a.toQuot b.toQuot)
private def qSmul (c : ℂ) (a : OpQuot d) : OpQuot d :=
  ofQuot (Quotient.lift (fun f => Quotient.mk (BddOp.opSetoid d) (c • f))
    (fun _ _ hf => Quotient.sound (BddOp.rel_smul c hf)) a.toQuot)
private def qNorm (a : OpQuot d) : ℝ :=
  Quotient.lift BddOp.opNorm (fun _ _ h => BddOp.opNorm_congr h) a.toQuot

private lemma qSub_mk (f g : BddOp d) : qAdd (mk f) (qNeg (mk g)) = mk (f - g) :=
  congrArg mk (BddOp.ext fun j => by simp [sub_eq_add_neg])

private lemma qNegAdd_mk (f g : BddOp d) : qAdd (qNeg (mk f)) (mk g) = mk (g - f) :=
  congrArg mk (BddOp.ext fun j => by simp [sub_eq_add_neg, add_comm])

private instance : NormedRing (OpQuot d) where
  add := qAdd
  add_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact congrArg mk (BddOp.ext fun j => by simp [add_assoc])
  zero := qZero
  zero_add a := by induction a using ind; exact congrArg mk (BddOp.ext fun j => by simp)
  add_zero a := by induction a using ind; exact congrArg mk (BddOp.ext fun j => by simp)
  nsmul := @nsmulRec (OpQuot d) ⟨qZero⟩ ⟨qAdd⟩
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  add_comm a b := by
    induction a using ind; induction b using ind
    exact congrArg mk (BddOp.ext fun j => by simp [add_comm])
  neg := qNeg
  zsmul := @zsmulRec (OpQuot d) ⟨qZero⟩ ⟨qAdd⟩ ⟨qNeg⟩ (@nsmulRec (OpQuot d) ⟨qZero⟩ ⟨qAdd⟩)
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel a := by induction a using ind; exact congrArg mk (BddOp.ext fun j => by simp)
  mul := qMul
  mul_assoc a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact congrArg mk (BddOp.ext fun j => by simp [mul_assoc])
  one := qOne
  one_mul a := by induction a using ind; exact congrArg mk (BddOp.ext fun j => by simp)
  mul_one a := by induction a using ind; exact congrArg mk (BddOp.ext fun j => by simp)
  left_distrib a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact congrArg mk (BddOp.ext fun j => by simp [mul_add])
  right_distrib a b c := by
    induction a using ind; induction b using ind; induction c using ind
    exact congrArg mk (BddOp.ext fun j => by simp [add_mul])
  zero_mul a := by induction a using ind; exact congrArg mk (BddOp.ext fun j => by simp)
  mul_zero a := by induction a using ind; exact congrArg mk (BddOp.ext fun j => by simp)
  norm := qNorm
  dist a b := qNorm (qAdd (qNeg a) b)
  dist_self a := by
    induction a using ind with
    | _ f =>
      rw [qNegAdd_mk]; change BddOp.opNorm (f - f) = 0
      have h : f - f = 0 := BddOp.ext fun j => by simp
      rw [h]; exact BddOp.opNorm_zero
  dist_comm a b := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        rw [qNegAdd_mk, qNegAdd_mk]; change BddOp.opNorm (g - f) = BddOp.opNorm (f - g)
        have h : g - f = -(f - g) := BddOp.ext fun j => by simp
        rw [h, BddOp.opNorm_neg]
  dist_triangle a b c := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        induction c using ind with
        | _ k =>
          rw [qNegAdd_mk, qNegAdd_mk, qNegAdd_mk]
          change BddOp.opNorm (k - f) ≤ BddOp.opNorm (g - f) + BddOp.opNorm (k - g)
          have h : k - f = (g - f) + (k - g) := BddOp.ext fun j => by simp [sub_eq_add_neg]; abel
          rw [h]; exact BddOp.opNorm_add_le _ _
  eq_of_dist_eq_zero {a b} h := by
    induction a using ind with
    | _ f =>
      induction b using ind with
      | _ g =>
        change qNorm (qAdd (qNeg (mk f)) (mk g)) = 0 at h
        rw [qNegAdd_mk] at h
        exact sound (BddOp.rel_symm ((BddOp.opNorm_eq_zero_iff (g - f)).mp h))
  dist_eq _ _ := rfl
  norm_mul_le a b := by
    induction a using ind with
    | _ f => induction b using ind with | _ g => exact BddOp.opNorm_mul_le f g

@[simp] private lemma mk_zero : mk (0 : BddOp d) = 0 := rfl
@[simp] private lemma mk_one : mk (1 : BddOp d) = 1 := rfl
@[simp] private lemma mk_add (f g : BddOp d) : mk f + mk g = mk (f + g) := rfl
@[simp] private lemma mk_neg (f : BddOp d) : -mk f = mk (-f) := rfl
@[simp] private lemma mk_mul (f g : BddOp d) : mk f * mk g = mk (f * g) := rfl
@[simp] private lemma norm_mk (f : BddOp d) : ‖mk f‖ = BddOp.opNorm f := rfl
@[simp] private lemma mk_sub (f g : BddOp d) : mk f - mk g = mk (f - g) := qSub_mk f g

private instance : Module ℂ (OpQuot d) where
  smul := qSmul
  one_smul a := by induction a using ind with | _ f => exact congrArg mk (BddOp.ext fun j => one_smul ℂ (f.val j))
  mul_smul c₁ c₂ a := by induction a using ind with | _ f => exact congrArg mk (BddOp.ext fun j => mul_smul c₁ c₂ (f.val j))
  smul_zero c := congrArg mk (BddOp.ext fun j => by change c • (0 : HOp d j) = 0; ext v; simp)
  smul_add c a b := by
    induction a using ind with
    | _ f => induction b using ind with | _ g => exact congrArg mk (BddOp.ext fun j => smul_add c (f.val j) (g.val j))
  add_smul c₁ c₂ a := by induction a using ind with | _ f => exact congrArg mk (BddOp.ext fun j => add_smul c₁ c₂ (f.val j))
  zero_smul a := by
    induction a using ind with
    | _ f => exact congrArg mk (BddOp.ext fun j => by change (0 : ℂ) • f.val j = 0; exact zero_smul ℂ (f.val j))

@[simp] private lemma mk_smul (c : ℂ) (f : BddOp d) : c • mk f = mk (c • f) := rfl

private instance : Algebra ℂ (OpQuot d) :=
  Algebra.ofModule
    (fun c a b => by
      induction a using ind; induction b using ind
      exact congrArg mk (BddOp.ext fun j => by simp [smul_mul_assoc]))
    (fun c a b => by
      induction a using ind; induction b using ind
      exact congrArg mk (BddOp.ext fun j => by simp [mul_smul_comm]))

private instance : NormedAlgebra ℂ (OpQuot d) where
  norm_smul_le c a := by induction a using ind with | _ f => exact BddOp.opNorm_smul_le c f

private def buildSeq (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => M 0
  | k + 1 => max (buildSeq M k + 1) (M (k + 1))

private lemma buildSeq_strictMono (M : ℕ → ℕ) : StrictMono (buildSeq M) :=
  strictMono_nat_of_lt_succ fun k =>
    lt_of_lt_of_le (Nat.lt_succ_self (buildSeq M k)) (le_max_left _ _)

private lemma buildSeq_ge (M : ℕ → ℕ) : ∀ k, M k ≤ buildSeq M k
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

/-- 算子序列商环的完备性 -/
private instance : CompleteSpace (OpQuot d) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hsub : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N, dist (u m) (u l) < (1 / 2 : ℝ) ^ k :=
    fun k => Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity)
  choose M hM using hsub
  let φ : ℕ → ℕ := buildSeq M
  have hφ_strict : StrictMono φ := buildSeq_strictMono M
  have hφ_ge : ∀ k, M k ≤ φ k := buildSeq_ge M
  have hstep : ∀ k, ‖u (φ (k + 1)) - u (φ k)‖ < (1 / 2 : ℝ) ^ k := by
    intro k
    have h1 : M k ≤ φ (k + 1) := (hφ_ge k).trans (hφ_strict.monotone (Nat.le_succ k))
    have h2 : M k ≤ φ k := hφ_ge k
    simpa [dist_eq_norm] using hM k (φ (k + 1)) h1 (φ k) h2
  choose f hf using fun k => exists_rep (u (φ k))
  have hf_diff : ∀ k, ∀ᶠ j in atTop, ‖(f (k + 1)).val j - (f k).val j‖ < (1 / 2 : ℝ) ^ k := by
    intro k
    have hlt : BddOp.opNorm (f (k + 1) - f k) < (1 / 2 : ℝ) ^ k := by
      have heq : mk (f (k + 1) - f k) = u (φ (k + 1)) - u (φ k) := by rw [← mk_sub, hf, hf]
      rw [← norm_mk, heq]; exact hstep k
    simpa [BddOp.sub_val] using BddOp.eventually_lt_of_opNorm_lt hlt
  choose K hK using fun k => eventually_atTop.mp (hf_diff k)
  let N : ℕ → ℕ := buildSeq K
  have hN_strict : StrictMono N := buildSeq_strictMono K
  have hN_ge : ∀ k, K k ≤ N k := buildSeq_ge K
  have hidx_ex : ∀ j, N 0 ≤ j → ∃ k, N k ≤ j ∧ j < N (k + 1) := by
    intro j hj
    have hbound : ∃ k, j < N k := ⟨j + 1, lt_of_lt_of_le (Nat.lt_succ_self j) (hN_strict.id_le (j + 1))⟩
    classical
    set m := Nat.find hbound with hm_def
    have hm_gt : j < N m := Nat.find_spec hbound
    have hm_pos : 0 < m := by
      by_contra h0; have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0; rw [hm0] at hm_gt; omega
    refine ⟨m - 1, ?_, by rwa [Nat.sub_add_cancel hm_pos]⟩
    have hle : ¬ j < N (m - 1) := by rw [hm_def]; exact Nat.find_min hbound (Nat.sub_lt hm_pos Nat.one_pos)
    omega
  have htelescope : ∀ m k j, m ≤ k → N k ≤ j → ‖(f k).val j - (f m).val j‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m k j hmk hj
    have hsum : ‖(f k).val j - (f m).val j‖ ≤ ∑ r ∈ Finset.Ico m k, ‖(f (r + 1)).val j - (f r).val j‖ := by
      clear hj
      induction k, hmk using Nat.le_induction with
      | base => simp
      | succ k hmk ih =>
        rw [Finset.sum_Ico_succ_top hmk]
        have htri : ‖(f (k + 1)).val j - (f m).val j‖ ≤
            ‖(f k).val j - (f m).val j‖ + ‖(f (k + 1)).val j - (f k).val j‖ := by
          have : (f (k + 1)).val j - (f m).val j =
              ((f k).val j - (f m).val j) + ((f (k + 1)).val j - (f k).val j) := by abel
          rw [this]; exact norm_add_le _ _
        exact htri.trans (add_le_add ih le_rfl)
    have hterm : ∑ r ∈ Finset.Ico m k, ‖(f (r + 1)).val j - (f r).val j‖ ≤
        ∑ r ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ r := by
      refine Finset.sum_le_sum fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      exact (hK r j ((hN_ge r).trans ((hN_strict.monotone hr.2.le).trans hj))).le
    have hgeom : ∑ r ∈ Finset.Ico m k, (1 / 2 : ℝ) ^ r = 2 * (1 / 2 : ℝ) ^ m - 2 * (1 / 2 : ℝ) ^ k := by
      clear hsum hterm hj
      induction k, hmk using Nat.le_induction with
      | base => simp
      | succ k hmk ih => rw [Finset.sum_Ico_succ_top hmk, ih]; ring
    have hge0 : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ k := by positivity
    linarith [hsum, hterm, hgeom, hge0]
  classical
  let gVal : ∀ j : ℕ, HOp d j := fun j =>
    if h : N 0 ≤ j then (f (Classical.choose (hidx_ex j h))).val j else 0
  have hg_diff : ∀ m j, N m ≤ j → ‖gVal j - (f m).val j‖ ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m j hmj
    have h0j : N 0 ≤ j := (hN_strict.monotone (Nat.zero_le m)).trans hmj
    simp only [gVal, dif_pos h0j]
    set k := Classical.choose (hidx_ex j h0j)
    have hk_spec : N k ≤ j ∧ j < N (k + 1) := Classical.choose_spec (hidx_ex j h0j)
    have hmk : m ≤ k := Nat.lt_succ_iff.mp (hN_strict.lt_iff_lt.mp (lt_of_le_of_lt hmj hk_spec.2))
    exact htelescope m k j hmk hk_spec.1
  have hg_bdd : ∃ C : ℝ, ∀ j : ℕ, ‖gVal j‖ ≤ C := by
    obtain ⟨C0, hC0⟩ := (f 0).bdd
    refine ⟨max C0 0 + 2, fun j => ?_⟩
    by_cases h0j : N 0 ≤ j
    · have hd := hg_diff 0 j h0j; simp only [pow_zero, mul_one] at hd
      have htri : ‖gVal j‖ ≤ ‖gVal j - (f 0).val j‖ + ‖(f 0).val j‖ := by
        simpa [sub_add_cancel] using norm_add_le (gVal j - (f 0).val j) ((f 0).val j)
      linarith [hC0 j, le_max_left C0 0]
    · simp only [gVal, dif_neg h0j, norm_zero]; linarith [le_max_right C0 0]
  let g : BddOp d := ⟨gVal, hg_bdd⟩
  refine ⟨mk g, ?_⟩
  have hsub_tendsto : Tendsto (u ∘ φ) atTop (𝓝 (mk g)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hpow : Tendsto (fun m : ℕ => 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hpow) ε hε
    refine ⟨M0, fun m hm => ?_⟩
    have hdist : dist (u (φ m)) (mk g) ≤ 2 * (1 / 2 : ℝ) ^ m := by
      rw [dist_comm, dist_eq_norm, ← hf m, mk_sub, norm_mk]
      exact BddOp.opNorm_le_of_eventually (eventually_atTop.mpr ⟨N m, fun j hj => hg_diff m j hj⟩)
    have hlt := hM0 m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    exact lt_of_le_of_lt hdist hlt
  exact tendsto_nhds_of_cauchySeq_of_subseq hu hφ_strict.tendsto_atTop hsub_tendsto

/-- 算子序列商环的直接有限性：`a * b = 1 → b * a = 1` -/
private lemma mul_eq_one_comm (a b : OpQuot d) (hab : a * b = 1) : b * a = 1 := by
  induction a using ind with
  | _ f =>
    induction b using ind with
    | _ g =>
      have hrel : BddOp.rel (f * g) 1 := exact hab
      obtain ⟨Cf, hCf⟩ := f.bdd; obtain ⟨Cg, hCg⟩ := g.bdd
      let Mf := max Cf 0; let Mg := max Cg 0
      have hCf' : ∀ j, ‖f.val j‖ ≤ Mf := fun j => (hCf j).trans (le_max_left _ _)
      have hCg' : ∀ j, ‖g.val j‖ ≤ Mg := fun j => (hCg j).trans (le_max_left _ _)
      have hev_half : ∀ᶠ j in atTop, ‖f.val j * g.val j - 1‖ < (1 / 2 : ℝ) := by
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hrel) (1 / 2) (by norm_num)
        refine eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
        have := hN j hj
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact this
      have hbound : ∀ᶠ j in atTop, ‖g.val j * f.val j - 1‖ ≤ 2 * Mg * Mf * ‖f.val j * g.val j - 1‖ := by
        filter_upwards [hev_half] with j hj
        set r : HOp d j := 1 - f.val j * g.val j
        have hr_norm : ‖r‖ = ‖f.val j * g.val j - 1‖ := norm_sub_rev 1 (f.val j * g.val j)
        have hr_lt1 : ‖r‖ < 1 := by linarith
        let u : (HOp d j)ˣ := Units.oneSub r hr_lt1
        have hu_val : (u : HOp d j) = f.val j * g.val j := by simp [u, Units.oneSub, r]
        have hright : f.val j * (g.val j * (↑u⁻¹ : HOp d j)) = 1 := by
          rw [← mul_assoc, ← hu_val, Units.mul_inv]
        -- 有限维空间上满线性映射即单线性映射，故左逆即右逆
        have hleft : (g.val j * (↑u⁻¹ : HOp d j)) * f.val j = 1 := by
          have hsurj : Function.Surjective (f.val j).toLinearMap := fun y =>
            ⟨(g.val j * (↑u⁻¹ : HOp d j)) y, by
              change (f.val j * (g.val j * (↑u⁻¹ : HOp d j))) y = y
              rw [hright]; rfl⟩
          have hinj : Function.Injective (f.val j).toLinearMap :=
            LinearMap.injective_iff_surjective.mpr hsurj
          refine ContinuousLinearMap.ext fun x => hinj ?_
          change (f.val j * (g.val j * (↑u⁻¹ : HOp d j))) (f.val j x) = f.val j x
          rw [hright]; rfl
        have h1_u : (1 - r) * (↑u⁻¹ : HOp d j) = 1 := by
          have h1 : (u : HOp d j) * (↑u⁻¹ : HOp d j) = 1 := Units.mul_inv u
          have hu_eq : (u : HOp d j) = 1 - r := by simp [hu_val, r]
          rwa [hu_eq] at h1
        have h3_u : (↑u⁻¹ : HOp d j) - r * (↑u⁻¹ : HOp d j) = 1 := by simpa [sub_mul, one_mul] using h1_u
        have huinv_sub : (1 : HOp d j) - (↑u⁻¹ : HOp d j) = -r * (↑u⁻¹ : HOp d j) := by
          calc (1 : HOp d j) - (↑u⁻¹ : HOp d j)
              = ((↑u⁻¹ : HOp d j) - r * (↑u⁻¹ : HOp d j)) - (↑u⁻¹ : HOp d j) := by rw [h3_u]
            _ = -(r * (↑u⁻¹ : HOp d j)) := sub_sub_cancel_left _ _
            _ = -r * (↑u⁻¹ : HOp d j) := (neg_mul r _).symm
        have hdiff_eq : g.val j * f.val j - 1 = g.val j * (-r * (↑u⁻¹ : HOp d j)) * f.val j := by
          calc g.val j * f.val j - 1
              = g.val j * 1 * f.val j - (g.val j * (↑u⁻¹ : HOp d j)) * f.val j := by rw [mul_one, hleft]
            _ = g.val j * (1 - (↑u⁻¹ : HOp d j)) * f.val j := by simp [mul_sub, sub_mul, mul_assoc]
            _ = g.val j * (-r * (↑u⁻¹ : HOp d j)) * f.val j := by rw [huinv_sub]
        have huinv_norm : ‖(↑u⁻¹ : HOp d j)‖ ≤ 2 := by
          have h3 : (↑u⁻¹ : HOp d j) = 1 + r * (↑u⁻¹ : HOp d j) := eq_add_of_sub_eq h3_u
          have htri : ‖(↑u⁻¹ : HOp d j)‖ ≤ ‖(1 : HOp d j)‖ + ‖r * (↑u⁻¹ : HOp d j)‖ := by
            conv_lhs => rw [h3]
            exact norm_add_le _ _
          have h1le : ‖(1 : HOp d j)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
          have hrmul : ‖r * (↑u⁻¹ : HOp d j)‖ ≤ (1 / 2) * ‖(↑u⁻¹ : HOp d j)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
          linarith
        rw [hdiff_eq]
        calc ‖g.val j * (-r * (↑u⁻¹ : HOp d j)) * f.val j‖
            ≤ ‖g.val j * (-r * (↑u⁻¹ : HOp d j))‖ * ‖f.val j‖ := norm_mul_le _ _
          _ ≤ (‖g.val j‖ * ‖-r * (↑u⁻¹ : HOp d j)‖) * ‖f.val j‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖g.val j‖ * (‖-r‖ * ‖(↑u⁻¹ : HOp d j)‖)) * ‖f.val j‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)) (norm_nonneg _)
          _ ≤ (Mg * (‖r‖ * 2)) * Mf := by
              rw [norm_neg]
              have hMg0 : 0 ≤ Mg := le_max_right _ _
              have hMf0 : 0 ≤ Mf := le_max_right _ _
              gcongr
              · exact hCg' j
              · exact hCf' j
          _ = 2 * Mg * Mf * ‖f.val j * g.val j - 1‖ := by rw [hr_norm]; ring
      apply sound
      change Tendsto (fun j => ‖g.val j * f.val j - 1‖) atTop (𝓝 0)
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
        (by simpa using hrel.const_mul (2 * Mg * Mf))

/-- 直接有限环中嵌套共轭幂等元必然相等 -/
private lemma idempotent_cancel (p q : OpQuot d) (u : (OpQuot d)ˣ)
    (pp : p * p = p) (pq : p * q = p) (qp : q * p = p) (uq : q = (u : OpQuot d) * p * (↑u⁻¹ : OpQuot d)) :
    p = q := by
  let a := (u : OpQuot d) * p
  let b := p * (↑u⁻¹ : OpQuot d)
  have ab : a * b = q := by
    dsimp [a, b]; rw [uq, mul_assoc, ← mul_assoc p p, pp]; simp [mul_assoc]
  have ba : b * a = p := by simp [a, b, mul_assoc, pp]
  have ap : a * p = a := by simp [a, mul_assoc, pp]
  have pb : p * b = b := by simp [b, ← mul_assoc, pp]
  have aq : a * q = a := by simp [a, mul_assoc, pq]
  have qb : q * b = b := by simp [b, ← mul_assoc, qp]
  have qa : q * a = a := by rw [← ab, mul_assoc, ba, ap]
  have bq : b * q = b := by rw [← ab, ← mul_assoc, ba, pb]
  have qq : q * q = q := by
    calc q * q = (a * b) * q := by rw [ab]
      _ = a * (b * q) := mul_assoc _ _ _
      _ = a * b := by rw [bq]
      _ = q := ab
  have proj : (1 - q) * (1 - q) = 1 - q := by simp [sub_mul, mul_sub, qq]
  have xy : (a + (1 - q)) * (b + (1 - q)) = 1 := by
    rw [add_mul, mul_add, mul_add, ab, proj, mul_sub, sub_mul, aq, qb]; simp
  have yx := mul_eq_one_comm _ _ xy
  rw [add_mul, mul_add, mul_add, ba, proj, mul_sub, sub_mul, bq, qa] at yx
  simp at yx
  calc p = (p + (1 - q)) - (1 - q) := by abel
    _ = 1 - (1 - q) := by rw [yx]
    _ = q := by abel

end OpQuot

/-- 有界算子序列诱导超滤子空间 `UltraHilb r` 上的有界线性算子 -/
private def ultraOp {r : ℕ → ℕ} (T : BddOp r) : UltraHilb r →L[ℂ] UltraHilb r := by
  let C := Classical.choose T.bdd
  have hC : ∀ j : ℕ, ‖T.val j‖ ≤ C := Classical.choose_spec T.bdd
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  have hC' : ∀ j, ‖T.val j‖ ≤ M := fun j => (hC j).trans (le_max_left _ _)
  let f₀ : BddVec r →ₗ[ℂ] BddVec r :=
    { toFun := fun v => ⟨fun j => T.val j (v.val j), by
        obtain ⟨Cv, hCv⟩ := v.bdd
        exact ⟨M * max Cv 0, fun j => ((T.val j).le_opNorm (v.val j)).trans
          (mul_le_mul (hC' j) ((hCv j).trans (le_max_left _ _)) (norm_nonneg _) hM)⟩⟩
      map_add' := fun u v => BddVec.ext fun j => map_add (T.val j) (u.val j) (v.val j)
      map_smul' := fun c u => BddVec.ext fun j => map_smul (T.val j) c (u.val j) }
  have hf₀_bdd : ∀ v : BddVec r, ‖f₀ v‖ ≤ M * ‖v‖ := by
    intro v
    rw [BddVec.norm_eq_limUnder, BddVec.norm_eq_limUnder]
    have hbdd_v : ∃ B : ℝ, ∀ j, |‖v.val j‖| ≤ B := by
      obtain ⟨Cv, hCv⟩ := v.bdd
      exact ⟨max Cv 0, fun j => by rw [abs_of_nonneg (norm_nonneg _)]; exact (hCv j).trans (le_max_left _ _)⟩
    have hbdd_Tv : ∃ B : ℝ, ∀ j, |‖(f₀ v).val j‖| ≤ B := by
      obtain ⟨Ctv, hCtv⟩ := (f₀ v).bdd
      exact ⟨max Ctv 0, fun j => by rw [abs_of_nonneg (norm_nonneg _)]; exact (hCtv j).trans (le_max_left _ _)⟩
    have ht1 := tendsto_ω_of_bdd_real hbdd_Tv
    have ht2 := (tendsto_ω_of_bdd_real hbdd_v).const_mul M
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun j =>
      ((T.val j).le_opNorm (v.val j)).trans (mul_le_mul_of_nonneg_right (hC' j) (norm_nonneg _)))
  let fCLM : BddVec r →L[ℂ] UltraHilb r :=
    (UniformSpace.Completion.toComplL.comp (LinearMap.mkContinuous f₀ M hf₀_bdd))
  exact fCLM.extend (UniformSpace.Completion.toComplL : BddVec r →L[ℂ] UltraHilb r)

private lemma ultraOp_coe {r : ℕ → ℕ} (T : BddOp r) (v : BddVec r) :
    ultraOp T (v : UltraHilb r) =
      (⟨fun j => T.val j (v.val j), by
        obtain ⟨C, hC⟩ := T.bdd; obtain ⟨Cv, hCv⟩ := v.bdd
        exact ⟨max C 0 * max Cv 0, fun j => ((T.val j).le_opNorm (v.val j)).trans
          (mul_le_mul ((hC j).trans (le_max_left _ _)) ((hCv j).trans (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _))⟩⟩ : BddVec r) := by
  unfold ultraOp
  exact ContinuousLinearMap.extend_eq _
    UniformSpace.Completion.denseRange_coe (UniformSpace.Completion.isUniformInducing_coe (BddVec r)) v

private lemma ultraOp_congr {r : ℕ → ℕ} {T₁ T₂ : BddOp r} (h : BddOp.rel T₁ T₂) :
    ultraOp T₁ = ultraOp T₂ := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hclosed : IsClosed {x : UltraHilb r | ultraOp T₁ x = ultraOp T₂ x} :=
    isClosed_eq (ultraOp T₁).continuous (ultraOp T₂).continuous
  have hsub : Set.range ((↑) : BddVec r → UltraHilb r) ⊆
      {x : UltraHilb r | ultraOp T₁ x = ultraOp T₂ x} := by
    rintro _ ⟨v, rfl⟩
    change ultraOp T₁ (v : UltraHilb r) = ultraOp T₂ (v : UltraHilb r)
    rw [ultraOp_coe, ultraOp_coe, ← sub_eq_zero]
    apply norm_eq_zero.mp
    rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe, BddVec.norm_eq_limUnder]
    obtain ⟨Cv, hCv⟩ := v.bdd
    have hlim0 : Tendsto (fun j => ‖T₁.val j (v.val j) - T₂.val j (v.val j)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
        (by simpa using h.mul_const (max Cv 0))
      have heq : T₁.val j (v.val j) - T₂.val j (v.val j) = (T₁.val j - T₂.val j) (v.val j) := rfl
      rw [heq]
      exact ((T₁.val j - T₂.val j).le_opNorm (v.val j)).trans
        (mul_le_mul_of_nonneg_left ((hCv j).trans (le_max_left _ _)) (norm_nonneg _))
    exact (hlim0.mono_left ω_le_atTop).limUnder_eq
  have hcl := closure_minimal hsub hclosed
  rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
  exact hcl (Set.mem_univ x)

private lemma ultraOp_one {r : ℕ → ℕ} : ultraOp (1 : BddOp r) = 1 := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hclosed : IsClosed {x : UltraHilb r | ultraOp (1 : BddOp r) x = x} :=
    isClosed_eq (ultraOp (1 : BddOp r)).continuous continuous_id
  have hsub : Set.range ((↑) : BddVec r → UltraHilb r) ⊆
      {x : UltraHilb r | ultraOp (1 : BddOp r) x = x} := by
    rintro _ ⟨v, rfl⟩; change ultraOp (1 : BddOp r) (v : UltraHilb r) = v
    rw [ultraOp_coe]
    congr 1
  have hcl := closure_minimal hsub hclosed
  rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
  exact hcl (Set.mem_univ x)

private lemma ultraOp_add {r : ℕ → ℕ} (T₁ T₂ : BddOp r) :
    ultraOp (T₁ + T₂) = ultraOp T₁ + ultraOp T₂ := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hclosed : IsClosed {x : UltraHilb r | ultraOp (T₁ + T₂) x = (ultraOp T₁ + ultraOp T₂) x} :=
    isClosed_eq (ultraOp (T₁ + T₂)).continuous (ultraOp T₁ + ultraOp T₂).continuous
  have hsub : Set.range ((↑) : BddVec r → UltraHilb r) ⊆
      {x : UltraHilb r | ultraOp (T₁ + T₂) x = (ultraOp T₁ + ultraOp T₂) x} := by
    rintro _ ⟨v, rfl⟩
    change ultraOp (T₁ + T₂) (v : UltraHilb r) = ultraOp T₁ (v : UltraHilb r) + ultraOp T₂ (v : UltraHilb r)
    rw [ultraOp_coe, ultraOp_coe, ultraOp_coe, ← UniformSpace.Completion.coe_add]
    congr 1
  have hcl := closure_minimal hsub hclosed
  rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
  exact hcl (Set.mem_univ x)

private lemma ultraOp_sub {r : ℕ → ℕ} (T₁ T₂ : BddOp r) :
    ultraOp (T₁ - T₂) = ultraOp T₁ - ultraOp T₂ := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hclosed : IsClosed {x : UltraHilb r | ultraOp (T₁ - T₂) x = (ultraOp T₁ - ultraOp T₂) x} :=
    isClosed_eq (ultraOp (T₁ - T₂)).continuous (ultraOp T₁ - ultraOp T₂).continuous
  have hsub : Set.range ((↑) : BddVec r → UltraHilb r) ⊆
      {x : UltraHilb r | ultraOp (T₁ - T₂) x = (ultraOp T₁ - ultraOp T₂) x} := by
    rintro _ ⟨v, rfl⟩
    change ultraOp (T₁ - T₂) (v : UltraHilb r) = ultraOp T₁ (v : UltraHilb r) - ultraOp T₂ (v : UltraHilb r)
    rw [ultraOp_coe, ultraOp_coe, ultraOp_coe, ← UniformSpace.Completion.coe_sub]
    congr 1
  have hcl := closure_minimal hsub hclosed
  rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
  exact hcl (Set.mem_univ x)

private lemma ultraOp_smul {r : ℕ → ℕ} (c : ℂ) (T : BddOp r) :
    ultraOp (c • T) = c • ultraOp T := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hclosed : IsClosed {x : UltraHilb r | ultraOp (c • T) x = (c • ultraOp T) x} :=
    isClosed_eq (ultraOp (c • T)).continuous (c • ultraOp T).continuous
  have hsub : Set.range ((↑) : BddVec r → UltraHilb r) ⊆
      {x : UltraHilb r | ultraOp (c • T) x = (c • ultraOp T) x} := by
    rintro _ ⟨v, rfl⟩
    change ultraOp (c • T) (v : UltraHilb r) = c • ultraOp T (v : UltraHilb r)
    rw [ultraOp_coe, ultraOp_coe, ← UniformSpace.Completion.coe_smul]
    congr 1
  have hcl := closure_minimal hsub hclosed
  rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
  exact hcl (Set.mem_univ x)

private lemma ultraOp_mul {r : ℕ → ℕ} (T₁ T₂ : BddOp r) :
    ultraOp (T₁ * T₂) = ultraOp T₁ * ultraOp T₂ := by
  refine ContinuousLinearMap.ext fun x => ?_
  have hclosed : IsClosed {x : UltraHilb r | ultraOp (T₁ * T₂) x = (ultraOp T₁ * ultraOp T₂) x} :=
    isClosed_eq (ultraOp (T₁ * T₂)).continuous (ultraOp T₁ * ultraOp T₂).continuous
  have hsub : Set.range ((↑) : BddVec r → UltraHilb r) ⊆
      {x : UltraHilb r | ultraOp (T₁ * T₂) x = (ultraOp T₁ * ultraOp T₂) x} := by
    rintro _ ⟨v, rfl⟩
    change ultraOp (T₁ * T₂) (v : UltraHilb r) = ultraOp T₁ (ultraOp T₂ (v : UltraHilb r))
    rw [ultraOp_coe, ultraOp_coe, ultraOp_coe]
    congr 1
  have hcl := closure_minimal hsub hclosed
  rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
  exact hcl (Set.mem_univ x)

private def BddOp.compSub {d : ℕ → ℕ} (sub : ℕ → ℕ) (f : BddOp d) : BddOp (d ∘ sub) :=
  ⟨fun k => f.val (sub k), by obtain ⟨C, hC⟩ := f.bdd; exact ⟨C, fun k => hC (sub k)⟩⟩

private lemma BddOp.compSub_one {d : ℕ → ℕ} (sub : ℕ → ℕ) :
    BddOp.compSub sub (1 : BddOp d) = 1 := BddOp.ext fun _ => rfl

private lemma BddOp.compSub_zero {d : ℕ → ℕ} (sub : ℕ → ℕ) :
    BddOp.compSub sub (0 : BddOp d) = 0 := BddOp.ext fun _ => rfl

private lemma BddOp.compSub_add {d : ℕ → ℕ} (sub : ℕ → ℕ) (f g : BddOp d) :
    BddOp.compSub sub (f + g) = BddOp.compSub sub f + BddOp.compSub sub g := BddOp.ext fun _ => rfl

private lemma BddOp.compSub_mul {d : ℕ → ℕ} (sub : ℕ → ℕ) (f g : BddOp d) :
    BddOp.compSub sub (f * g) = BddOp.compSub sub f * BddOp.compSub sub g := BddOp.ext fun _ => rfl

private lemma BddOp.compSub_smul {d : ℕ → ℕ} (sub : ℕ → ℕ) (c : ℂ) (f : BddOp d) :
    BddOp.compSub sub (c • f) = c • BddOp.compSub sub f := BddOp.ext fun _ => rfl

/-- 将 `OpQuot d` 沿严格递增子列 `sub` 映入 `UltraHilb (d ∘ sub) →L[ℂ] UltraHilb (d ∘ sub)` 的代数同态 -/
private def ultraHom {d : ℕ → ℕ} (sub : ℕ → ℕ) (hsub : StrictMono sub) :
    OpQuot d →ₐ[ℂ] (UltraHilb (d ∘ sub) →L[ℂ] UltraHilb (d ∘ sub)) :=
  { toFun := fun a =>
      Quotient.lift
        (fun f : BddOp d => ultraOp (BddOp.compSub sub f))
        (fun f g (hrel : BddOp.rel f g) => ultraOp_congr (hrel.comp hsub.tendsto_atTop))
        a.toQuot
    map_one' := by
      change ultraOp (BddOp.compSub sub (1 : BddOp d)) = 1
      rw [BddOp.compSub_one, ultraOp_one]
    map_mul' := fun a b => by
      induction a using OpQuot.ind with
      | _ f =>
        induction b using OpQuot.ind with
        | _ g =>
          change ultraOp (BddOp.compSub sub (f * g)) =
            ultraOp (BddOp.compSub sub f) * ultraOp (BddOp.compSub sub g)
          rw [BddOp.compSub_mul, ultraOp_mul]
    map_zero' := by
      change ultraOp (BddOp.compSub sub (0 : BddOp d)) = 0
      rw [BddOp.compSub_zero]
      have h0 : (0 : BddOp (d ∘ sub)) = (0 : ℂ) • (1 : BddOp (d ∘ sub)) :=
        BddOp.ext fun j =>
          (zero_smul ℂ (1 : MatHS (d (sub j)) →L[ℂ] MatHS (d (sub j)))).symm
      rw [h0, ultraOp_smul, zero_smul]
    map_add' := fun a b => by
      induction a using OpQuot.ind with
      | _ f =>
        induction b using OpQuot.ind with
        | _ g =>
          change ultraOp (BddOp.compSub sub (f + g)) =
            ultraOp (BddOp.compSub sub f) + ultraOp (BddOp.compSub sub g)
          rw [BddOp.compSub_add, ultraOp_add]
    commutes' := fun c => by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      change ultraOp (BddOp.compSub sub (c • (1 : BddOp d))) =
        c • (1 : UltraHilb (d ∘ sub) →L[ℂ] UltraHilb (d ∘ sub))
      rw [BddOp.compSub_smul, BddOp.compSub_one, ultraOp_smul, ultraOp_one] }

/-- 核心桥梁引理：若 `a ∈ OpQuot d` 在所有子列超滤子表示下的算子范数都 ≤ C，则 ‖a‖ ≤ C -/
private lemma norm_le_of_ultraHom_le {d : ℕ → ℕ} (a : OpQuot d) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (sub : ℕ → ℕ) (hsub : StrictMono sub), ‖ultraHom sub hsub a‖ ≤ C) :
    ‖a‖ ≤ C := by
  induction a using OpQuot.ind with
  | _ f =>
    by_contra hgt
    push Not at hgt
    set t : ℝ := (C + ‖OpQuot.mk f‖) / 2 with ht_def
    have hCt : C < t := by rw [ht_def]; linarith
    have ht_lt : t < BddOp.opNorm f := by rw [ht_def]; rw [OpQuot.norm_mk] at hgt ⊢; linarith
    have hfreq : ∃ᶠ j in atTop, t < ‖f.val j‖ :=
      frequently_lt_of_lt_limsup (BddOp.isCoboundedUnder_norm f) ht_lt
    -- 从 hfreq 抽取严格递增子列 sub
    have hex_next : ∀ m : ℕ, ∃ j ≥ m, t < ‖f.val j‖ := fun m =>
      (frequently_atTop.mp hfreq) m
    choose next hnext_ge hnext_gt using hex_next
    let sub : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
    have hsub_strict : StrictMono sub := strictMono_nat_of_lt_succ fun k =>
      lt_of_lt_of_le (Nat.lt_succ_self (sub k)) (hnext_ge (sub k + 1))
    have hsub_gt : ∀ k, t < ‖f.val (sub k)‖ := by
      intro k; cases k with | zero => exact hnext_gt 0 | succ k => exact hnext_gt (sub k + 1)
    -- 对每个 k，选取单位向量 v k 使得 t < ‖f.val (sub k) (v k)‖
    have hv_ex : ∀ k, ∃ v : MatHS (d (sub k)), ‖v‖ = 1 ∧ t < ‖f.val (sub k) v‖ := by
      intro k
      have hlt : t < ‖f.val (sub k)‖ := hsub_gt k
      have ht_pos : 0 < t := lt_of_le_of_lt hC hCt
      by_contra hno
      push Not at hno
      have hle : ‖f.val (sub k)‖ ≤ t := by
        refine ContinuousLinearMap.opNorm_le_bound _ ht_pos.le fun x => ?_
        by_cases hx : x = 0
        · rw [hx, map_zero, norm_zero, mul_zero]
        · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
          let u : MatHS (d (sub k)) := ((‖x‖⁻¹ : ℝ) : ℂ) • x
          have hu1 : ‖u‖ = 1 := by
            rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
          have hle_u := hno u hu1
          have heq : f.val (sub k) u = ((‖x‖⁻¹ : ℝ) : ℂ) • f.val (sub k) x := map_smul _ _ _
          rw [heq, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hle_u
          rw [mul_comm]
          exact (inv_mul_le_iff₀ hx_pos).mp hle_u
      linarith
    choose v hv1 hvt using hv_ex
    let bv : BddVec (d ∘ sub) := ⟨v, ⟨1, fun k => (hv1 k).le⟩⟩
    have hbv_norm : ‖(bv : UltraHilb (d ∘ sub))‖ = 1 := by
      rw [UniformSpace.Completion.norm_coe, BddVec.norm_eq_limUnder]
      have hfn : (fun k => ‖bv.val k‖) = fun _ => (1 : ℝ) := by ext k; exact hv1 k
      rw [hfn]; exact tendsto_const_nhds.limUnder_eq
    have hT_norm : t ≤ ‖ultraHom sub hsub_strict (OpQuot.mk f) (bv : UltraHilb (d ∘ sub))‖ := by
      change t ≤ ‖ultraOp _ (bv : UltraHilb (d ∘ sub))‖
      rw [ultraOp_coe, UniformSpace.Completion.norm_coe, BddVec.norm_eq_limUnder]
      have hbdd_r : ∃ B : ℝ, ∀ k, |‖f.val (sub k) (v k)‖| ≤ B := by
        obtain ⟨Cf, hCf⟩ := f.bdd
        exact ⟨max Cf 0, fun k => by
          rw [abs_of_nonneg (norm_nonneg _)]
          exact ((f.val (sub k)).le_opNorm (v k)).trans (by rw [hv1 k, mul_one]; exact (hCf _).trans (le_max_left _ _))⟩
      exact ge_of_tendsto (tendsto_ω_of_bdd_real hbdd_r) (Eventually.of_forall fun k => (hvt k).le)
    have hleC := h sub hsub_strict
    have hleC' : ‖ultraHom sub hsub_strict (OpQuot.mk f) (bv : UltraHilb (d ∘ sub))‖ ≤ C := by
      calc ‖ultraHom sub hsub_strict (OpQuot.mk f) (bv : UltraHilb (d ∘ sub))‖
          ≤ ‖ultraHom sub hsub_strict (OpQuot.mk f)‖ * ‖(bv : UltraHilb (d ∘ sub))‖ :=
            (ultraHom sub hsub_strict (OpQuot.mk f)).le_opNorm _
        _ = ‖ultraHom sub hsub_strict (OpQuot.mk f)‖ := by rw [hbv_norm, mul_one]
        _ ≤ C := hleC
    linarith

/- ### 模块 5：矩阵共轭等距 `adOp`、`hsDist ≤ opDist` 与 `hsDist` 的酉不变性 -/

/-- `MatHS n` 的范数平方等于矩阵元素模平方之和 -/
private lemma matToHS_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖matToHS A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

/-- `hsDist` 用 `matToHS` 的范数表示 -/
private lemma hsDist_eq_norm_div {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) :
    hsDist u v = ‖matToHS ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ))‖ / Real.sqrt n := by
  unfold hsDist
  have hsum_eq : (∑ i : Fin n, ∑ j : Fin n,
      ‖(u : Matrix (Fin n) (Fin n) ℂ) i j - (v : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2) =
      ‖matToHS ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ))‖ ^ 2 :=
    (matToHS_norm_sq _).symm
  rw [Real.sqrt_div (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    hsum_eq, Real.sqrt_sq (norm_nonneg _)]

/-- 矩阵左乘在 `MatHS n` 上由 `toEuclideanCLM` 算子范数控制：`‖matToHS (M * A)‖ ≤ ‖toEuclideanCLM M‖ * ‖matToHS A‖` -/
private lemma norm_matToHS_mul_left_le {n : ℕ} (M A : Matrix (Fin n) (Fin n) ℂ) :
    ‖matToHS (M * A)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖matToHS A‖ := by
  have hsq : ‖matToHS (M * A)‖ ^ 2 ≤ (‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖matToHS A‖) ^ 2 := by
    rw [mul_pow, matToHS_norm_sq, matToHS_norm_sq]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    let col : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i => A i j)
    have hcol_sq : ‖col‖ ^ 2 = ∑ i : Fin n, ‖A i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hMcol_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M col‖ ^ 2 = ∑ i : Fin n, ‖(M * A) i j‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      have heq : (Matrix.toEuclideanCLM (𝕜 := ℂ) M col) i = (M * A) i j := by
        change (M.mulVec (fun k => A k j)) i = (M * A) i j
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [heq]
    rw [← hcol_sq, ← hMcol_sq]
    have hle := (Matrix.toEuclideanCLM (𝕜 := ℂ) M).le_opNorm col
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M col), norm_nonneg col,
      norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M)]
  nlinarith [norm_nonneg (matToHS (M * A)),
    mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) M)) (norm_nonneg (matToHS A))]

/-- 矩阵右乘在 `MatHS n` 上由 `toEuclideanCLM` 算子范数控制 -/
private lemma norm_matToHS_mul_right_le {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℂ) :
    ‖matToHS (A * M)‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖matToHS A‖ := by
  have hstar_norm : ∀ B : Matrix (Fin n) (Fin n) ℂ, ‖matToHS (star B)‖ = ‖matToHS B‖ := by
    intro B
    have hsq : ‖matToHS (star B)‖ ^ 2 = ‖matToHS B‖ ^ 2 := by
      rw [matToHS_norm_sq, matToHS_norm_sq, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ‖(starRingEnd ℂ) (B i j)‖ ^ 2 = ‖B i j‖ ^ 2
      rw [Complex.norm_conj]
    nlinarith [norm_nonneg (matToHS (star B)), norm_nonneg (matToHS B)]
  have hMstar : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (star M)‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
    rw [map_star]
    change ‖ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) M)‖ =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖
    exact ContinuousLinearMap.adjoint.norm_map _
  calc ‖matToHS (A * M)‖ = ‖matToHS (star (A * M))‖ := (hstar_norm _).symm
    _ = ‖matToHS (star M * star A)‖ := by rw [star_mul]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (star M)‖ * ‖matToHS (star A)‖ := norm_matToHS_mul_left_le _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ * ‖matToHS A‖ := by rw [hMstar, hstar_norm]

/-- 酉矩阵的算子范数 ≤ 1 -/
private lemma unitary_toEuclideanCLM_norm_le {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin n) (Fin n) ℂ)
  have hunit : star T * T = 1 := by
    rw [← map_star, ← map_mul, U.property.1, map_one]
  have hcs : ‖T‖ * ‖T‖ ≤ 1 :=
    (CStarRing.norm_mul_self_le T).trans (by rw [hunit]; exact ContinuousLinearMap.norm_id_le)
  nlinarith [norm_nonneg T]

/-- 酉矩阵左右乘保持 `matToHS` 范数不变 -/
private lemma norm_matToHS_unitary_left {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖matToHS ((U : Matrix (Fin n) (Fin n) ℂ) * A)‖ = ‖matToHS A‖ := by
  have h1 : ‖matToHS ((U : Matrix (Fin n) (Fin n) ℂ) * A)‖ ≤ ‖matToHS A‖ :=
    (norm_matToHS_mul_left_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (unitary_toEuclideanCLM_norm_le U) (norm_nonneg (matToHS A)))
  have h2 : ‖matToHS A‖ ≤ ‖matToHS ((U : Matrix (Fin n) (Fin n) ℂ) * A)‖ := by
    have hinv : ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        ((U : Matrix (Fin n) (Fin n) ℂ) * A) = A := by
      rw [← Matrix.mul_assoc]
      have : ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        change (U⁻¹ * U : Matrix.unitaryGroup (Fin n) ℂ).val = 1; rw [inv_mul_cancel]; rfl
      rw [this, Matrix.one_mul]
    calc ‖matToHS A‖ = ‖matToHS (((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((U : Matrix (Fin n) (Fin n) ℂ) * A))‖ := by rw [hinv]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ *
            ‖matToHS ((U : Matrix (Fin n) (Fin n) ℂ) * A)‖ := norm_matToHS_mul_left_le _ _
      _ ≤ 1 * ‖matToHS ((U : Matrix (Fin n) (Fin n) ℂ) * A)‖ :=
            mul_le_mul_of_nonneg_right (unitary_toEuclideanCLM_norm_le U⁻¹) (norm_nonneg _)
      _ = ‖matToHS ((U : Matrix (Fin n) (Fin n) ℂ) * A)‖ := one_mul _
  exact le_antisymm h1 h2

private lemma norm_matToHS_unitary_right {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (U : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖matToHS (A * (U : Matrix (Fin n) (Fin n) ℂ))‖ = ‖matToHS A‖ := by
  have h1 : ‖matToHS (A * (U : Matrix (Fin n) (Fin n) ℂ))‖ ≤ ‖matToHS A‖ :=
    (norm_matToHS_mul_right_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (unitary_toEuclideanCLM_norm_le U) (norm_nonneg (matToHS A)))
  have h2 : ‖matToHS A‖ ≤ ‖matToHS (A * (U : Matrix (Fin n) (Fin n) ℂ))‖ := by
    have hinv : (A * (U : Matrix (Fin n) (Fin n) ℂ)) *
        ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = A := by
      rw [Matrix.mul_assoc]
      have : (U : Matrix (Fin n) (Fin n) ℂ) *
          ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        change (U * U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val = 1; rw [mul_inv_cancel]; rfl
      rw [this, Matrix.mul_one]
    calc ‖matToHS A‖ = ‖matToHS ((A * (U : Matrix (Fin n) (Fin n) ℂ)) *
            ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))‖ := by rw [hinv]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)‖ *
            ‖matToHS (A * (U : Matrix (Fin n) (Fin n) ℂ))‖ := norm_matToHS_mul_right_le _ _
      _ ≤ 1 * ‖matToHS (A * (U : Matrix (Fin n) (Fin n) ℂ))‖ :=
            mul_le_mul_of_nonneg_right (unitary_toEuclideanCLM_norm_le U⁻¹) (norm_nonneg _)
      _ = ‖matToHS (A * (U : Matrix (Fin n) (Fin n) ℂ))‖ := one_mul _
  exact le_antisymm h1 h2

/-- `hsDist ≤ opDist` -/
private lemma hsDist_le_opDist {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) :
    hsDist u v ≤ opDist u v := by
  by_cases hn : n = 0
  · subst hn; simp [hsDist, opDist]
  · have hn_pos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [hsDist_eq_norm_div]
    have h1 : ‖matToHS (1 : Matrix (Fin n) (Fin n) ℂ)‖ = Real.sqrt n := by
      have hsq : ‖matToHS (1 : Matrix (Fin n) (Fin n) ℂ)‖ ^ 2 = n := by
        rw [matToHS_norm_sq]
        have hrow : ∀ i : Fin n, ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) ℂ) i j‖ ^ 2 = 1 := by
          intro i
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Matrix.one_apply_ne (Ne.symm hji)]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp [hrow]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hn_pos), ← h1]
    have hmul := norm_matToHS_mul_left_le
      ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ)) (1 : Matrix (Fin n) (Fin n) ℂ)
    simpa [opDist] using hmul

/-- `hsDist` 的三角不等式与左右酉不变性 -/
private lemma hsDist_triangle {n : ℕ} (u v w : Matrix.unitaryGroup (Fin n) ℂ) :
    hsDist u w ≤ hsDist u v + hsDist v w := by
  rw [hsDist_eq_norm_div, hsDist_eq_norm_div, hsDist_eq_norm_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  have heq : matToHS ((u : Matrix (Fin n) (Fin n) ℂ) - (w : Matrix (Fin n) (Fin n) ℂ)) =
      matToHS ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ)) +
      matToHS ((v : Matrix (Fin n) (Fin n) ℂ) - (w : Matrix (Fin n) (Fin n) ℂ)) := by
    ext ⟨i, j⟩; simp [matToHS]
  rw [heq]; exact norm_add_le _ _

private lemma hsDist_mul_left {n : ℕ} (w u v : Matrix.unitaryGroup (Fin n) ℂ) :
    hsDist (w * u) (w * v) = hsDist u v := by
  rw [hsDist_eq_norm_div, hsDist_eq_norm_div]
  congr 1
  have heq : ((w * u : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) -
      ((w * v : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (w : Matrix (Fin n) (Fin n) ℂ) * ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ)) := by
    simp [Matrix.mul_sub]
  rw [heq, norm_matToHS_unitary_left]

private lemma hsDist_mul_right {n : ℕ} (u v w : Matrix.unitaryGroup (Fin n) ℂ) :
    hsDist (u * w) (v * w) = hsDist u v := by
  rw [hsDist_eq_norm_div, hsDist_eq_norm_div]
  congr 1
  have heq : ((u * w : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) -
      ((v * w : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ)) * (w : Matrix (Fin n) (Fin n) ℂ) := by
    simp [Matrix.sub_mul]
  rw [heq, norm_matToHS_unitary_right]

private lemma hsDist_comm {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ) :
    hsDist u v = hsDist v u := by
  rw [hsDist_eq_norm_div, hsDist_eq_norm_div]
  congr 1
  have heq : matToHS ((u : Matrix (Fin n) (Fin n) ℂ) - (v : Matrix (Fin n) (Fin n) ℂ)) =
      -matToHS ((v : Matrix (Fin n) (Fin n) ℂ) - (u : Matrix (Fin n) (Fin n) ℂ)) := by
    ext ⟨i, j⟩; simp [matToHS]
  rw [heq, norm_neg]

/-- 酉矩阵共轭作用 `A ↦ U * A * U⁻¹` 作为 `MatHS n` 上的线性等距同构 -/
private def adIso {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) : MatHS n ≃ₗᵢ[ℂ] MatHS n where
  toFun v := matToHS ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat v * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val)
  invFun v := matToHS ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val * hsToMat v * (U : Matrix (Fin n) (Fin n) ℂ))
  left_inv v := by
    ext ⟨i, j⟩
    have h1 : (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val * (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      change (U⁻¹ * U : Matrix.unitaryGroup (Fin n) ℂ).val = 1; rw [inv_mul_cancel]; rfl
    have hmat : (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val *
        ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat v * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) *
        (U : Matrix (Fin n) (Fin n) ℂ) = hsToMat v := by
      calc (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val *
            ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat v * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) *
            (U : Matrix (Fin n) (Fin n) ℂ)
          = ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val * (U : Matrix (Fin n) (Fin n) ℂ)) *
              hsToMat v * ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val * (U : Matrix (Fin n) (Fin n) ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * hsToMat v * 1 := by rw [h1]
        _ = hsToMat v := by rw [Matrix.one_mul, Matrix.mul_one]
    change ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val *
      ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat v * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) *
      (U : Matrix (Fin n) (Fin n) ℂ)) i j = v (i, j)
    rw [hmat]; rfl
  right_inv v := by
    ext ⟨i, j⟩
    have h1 : (U : Matrix (Fin n) (Fin n) ℂ) * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val = 1 := by
      change (U * U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val = 1; rw [mul_inv_cancel]; rfl
    have hmat : (U : Matrix (Fin n) (Fin n) ℂ) *
        ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val * hsToMat v * (U : Matrix (Fin n) (Fin n) ℂ)) *
        (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val = hsToMat v := by
      calc (U : Matrix (Fin n) (Fin n) ℂ) *
            ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val * hsToMat v * (U : Matrix (Fin n) (Fin n) ℂ)) *
            (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val
          = ((U : Matrix (Fin n) (Fin n) ℂ) * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) *
              hsToMat v * ((U : Matrix (Fin n) (Fin n) ℂ) * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) := by
            simp only [Matrix.mul_assoc]
        _ = 1 * hsToMat v * 1 := by rw [h1]
        _ = hsToMat v := by rw [Matrix.one_mul, Matrix.mul_one]
    change ((U : Matrix (Fin n) (Fin n) ℂ) *
      ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val * hsToMat v * (U : Matrix (Fin n) (Fin n) ℂ)) *
      (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) i j = v (i, j)
    rw [hmat]; rfl
  map_add' v w := by
    ext ⟨i, j⟩
    have hadd : hsToMat (v + w) = hsToMat v + hsToMat w := rfl
    change ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat (v + w) *
        (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) i j =
      ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat v * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) i j +
      ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat w * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) i j
    rw [hadd, Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' c v := by
    ext ⟨i, j⟩
    have hsmul : hsToMat (c • v) = c • hsToMat v := rfl
    change ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat (c • v) *
        (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) i j =
      c * ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat v * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) i j
    rw [hsmul, Matrix.mul_smul, Matrix.smul_mul]; rfl
  norm_map' v := by
    change ‖matToHS ((U : Matrix (Fin n) (Fin n) ℂ) * hsToMat v *
      (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val)‖ = ‖v‖
    rw [norm_matToHS_unitary_right, norm_matToHS_unitary_left]
    rfl

private lemma adIso_mul {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    (adIso (U * V)).toLinearIsometry.toContinuousLinearMap =
      (adIso U).toLinearIsometry.toContinuousLinearMap * (adIso V).toLinearIsometry.toContinuousLinearMap := by
  ext v ⟨i, j⟩
  change (((U * V : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * hsToMat v *
      (((U * V)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) i j =
    ((U : Matrix (Fin n) (Fin n) ℂ) *
      ((V : Matrix (Fin n) (Fin n) ℂ) * hsToMat v * (V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) *
      (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) i j
  have hinv : (((U * V)⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
      (V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val := by
    rw [mul_inv_rev]; rfl
  rw [hinv]
  simp only [Submonoid.coe_mul, Matrix.mul_assoc]

private lemma adIso_diff_le {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℂ) :
    ‖(adIso U).toLinearIsometry.toContinuousLinearMap -
      (adIso V).toLinearIsometry.toContinuousLinearMap‖ ≤ 2 * opDist U V := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold opDist; positivity) fun v => ?_
  have hsub : (adIso U v - adIso V v) =
      matToHS (((U : Matrix (Fin n) (Fin n) ℂ) - (V : Matrix (Fin n) (Fin n) ℂ)) *
        hsToMat v * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val) +
      matToHS ((V : Matrix (Fin n) (Fin n) ℂ) * hsToMat v *
        ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val - (V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val)) := by
    ext ⟨i, j⟩
    simp [adIso, matToHS, hsToMat, Matrix.sub_mul, Matrix.mul_sub]
  have h1 : ‖matToHS (((U : Matrix (Fin n) (Fin n) ℂ) - (V : Matrix (Fin n) (Fin n) ℂ)) *
      hsToMat v * (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val)‖ ≤ opDist U V * ‖v‖ := by
    rw [norm_matToHS_unitary_right]
    exact norm_matToHS_mul_left_le _ _
  have hinv_op : ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val - (V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val)‖ =
      opDist U V := by
    have hstar : (U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val - (V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val =
        star ((U : Matrix (Fin n) (Fin n) ℂ) - (V : Matrix (Fin n) (Fin n) ℂ)) := by
      rw [star_sub]; rfl
    rw [hstar, map_star]
    change ‖ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((U : Matrix (Fin n) (Fin n) ℂ) - (V : Matrix (Fin n) (Fin n) ℂ)))‖ = opDist U V
    rw [ContinuousLinearMap.adjoint.norm_map]; rfl
  have h2 : ‖matToHS ((V : Matrix (Fin n) (Fin n) ℂ) * hsToMat v *
      ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val - (V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val))‖ ≤
      opDist U V * ‖v‖ := by
    calc _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val - (V⁻¹ : Matrix.unitaryGroup (Fin n) ℂ).val)‖ *
          ‖matToHS ((V : Matrix (Fin n) (Fin n) ℂ) * hsToMat v)‖ := norm_matToHS_mul_right_le _ _
      _ = opDist U V * ‖v‖ := by rw [hinv_op, norm_matToHS_unitary_left]; rfl
  change ‖adIso U v - adIso V v‖ ≤ 2 * opDist U V * ‖v‖
  rw [hsub]
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ opDist U V * ‖v‖ + opDist U V * ‖v‖ := add_le_add h1 h2
    _ = 2 * opDist U V * ‖v‖ := by ring

/-- 第六步独立引理：由 `adIso` 近似交换导出换位子 `(u*c*u⁻¹)*l*(u*c*u⁻¹)⁻¹*l⁻¹` 在 `hsDist` 下趋于 `1` -/
private lemma hsDist_commutator_tendsto_zero_of_adIso
    (G : Type) [Group G] (d : ℕ → ℕ)
    (φ : ∀ j, G → Matrix.unitaryGroup (Fin (d j)) ℂ)
    (hmul : ∀ a b : G, Tendsto (fun j => opDist (φ j (a * b)) (φ j a * φ j b)) atTop (𝓝 0))
    (hinv_op : ∀ g : G, Tendsto (fun j => opDist (φ j g⁻¹) (φ j g)⁻¹) atTop (𝓝 0))
    (u c l : G)
    (hcomm_l_u : Tendsto (fun j => ‖adIso (φ j l) (adIso (φ j u)
      ((((Real.sqrt (d j))⁻¹ : ℝ) : ℂ) • matToHS (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ))) -
      adIso (φ j u)
      ((((Real.sqrt (d j))⁻¹ : ℝ) : ℂ) • matToHS (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ))‖) atTop (𝓝 0)) :
    Tendsto (fun j => hsDist (φ j ((u * c * u⁻¹) * l * (u * c * u⁻¹)⁻¹ * l⁻¹)) 1) atTop (𝓝 0) := by
  let scale : ∀ j : ℕ, ℝ := fun j => (Real.sqrt (d j))⁻¹
  let vc : ∀ j : ℕ, MatHS (d j) := fun j =>
    (scale j : ℂ) • matToHS (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ)
  let U := fun j => φ j u * φ j c * (φ j u)⁻¹
  have hhs_nonneg : ∀ {n : ℕ} (a b : Matrix.unitaryGroup (Fin n) ℂ), 0 ≤ hsDist a b :=
    fun _ _ => Real.sqrt_nonneg _
  have hU_approx : Tendsto (fun j => opDist (φ j (u * c * u⁻¹)) (U j)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j => opDist (φ j (u * c * u⁻¹)) (φ j (u * c) * φ j u⁻¹) +
        (opDist (φ j (u * c)) (φ j u * φ j c) + opDist (φ j u⁻¹) (φ j u)⁻¹)) atTop (𝓝 0) := by
      simpa using (hmul (u * c) u⁻¹).add ((hmul u c).add (hinv_op u))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
    have htri : opDist (φ j (u * c * u⁻¹)) (U j) ≤
        opDist (φ j (u * c * u⁻¹)) (φ j (u * c) * φ j u⁻¹) +
        (opDist (φ j (u * c) * φ j u⁻¹) (φ j u * φ j c * φ j u⁻¹) +
         opDist (φ j u * φ j c * φ j u⁻¹) (U j)) := by
      have h1 : ∀ a b c : Matrix.unitaryGroup (Fin (d j)) ℂ, opDist a c ≤ opDist a b + opDist b c := by
        intro a b c; unfold opDist
        have heq : ((a : Matrix (Fin (d j)) (Fin (d j)) ℂ) - c) =
            ((a : Matrix (Fin (d j)) (Fin (d j)) ℂ) - b) + ((b : Matrix (Fin (d j)) (Fin (d j)) ℂ) - c) := by abel
        rw [heq, map_add]; exact norm_add_le _ _
      have ha := h1 (φ j (u * c * u⁻¹)) (φ j (u * c) * φ j u⁻¹) (U j)
      have hb := h1 (φ j (u * c) * φ j u⁻¹) (φ j u * φ j c * φ j u⁻¹) (U j)
      linarith
    have h2 : opDist (φ j (u * c) * φ j u⁻¹) (φ j u * φ j c * φ j u⁻¹) ≤
        opDist (φ j (u * c)) (φ j u * φ j c) := by
      unfold opDist
      have heq : (((φ j (u * c) * φ j u⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
          ((φ j u * φ j c * φ j u⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ)) =
          (((φ j (u * c) : Matrix (Fin (d j)) (Fin (d j)) ℂ) - ((φ j u * φ j c : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ)) *
            (φ j u⁻¹ : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := by simp [Matrix.sub_mul]
      rw [heq, map_mul]
      exact (norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left (unitary_toEuclideanCLM_norm_le (φ j u⁻¹)) (norm_nonneg _)).trans
          (by rw [mul_one]))
    have h3 : opDist (φ j u * φ j c * φ j u⁻¹) (U j) ≤ opDist (φ j u⁻¹) (φ j u)⁻¹ := by
      unfold opDist U
      have heq : (((φ j u * φ j c * φ j u⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
          ((φ j u * φ j c * (φ j u)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ)) =
          ((φ j u * φ j c : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) *
            ((φ j u⁻¹ : Matrix (Fin (d j)) (Fin (d j)) ℂ) - ((φ j u)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val) := by
        simp [Matrix.mul_sub]
      rw [heq, map_mul]
      exact (norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_right (unitary_toEuclideanCLM_norm_le (φ j u * φ j c)) (norm_nonneg _)).trans
          (by rw [one_mul]))
    linarith
  have hcomm_hs : ∀ j, hsDist (U j * φ j l * (U j)⁻¹ * (φ j l)⁻¹) 1 =
      ‖adIso (φ j l) (adIso (φ j u) (vc j)) - adIso (φ j u) (vc j)‖ := by
    intro j
    have heq1 : hsDist (U j * φ j l * (U j)⁻¹ * (φ j l)⁻¹) 1 =
        hsDist (φ j l * U j * (φ j l)⁻¹) (U j) := by
      calc hsDist (U j * φ j l * (U j)⁻¹ * (φ j l)⁻¹) 1
          = hsDist (U j * φ j l) (φ j l * U j) := by
            rw [← hsDist_mul_right _ _ (φ j l), one_mul, mul_assoc (U j * φ j l * (U j)⁻¹),
              inv_mul_cancel, mul_one, ← hsDist_mul_right _ _ (U j), mul_assoc (U j * φ j l),
              inv_mul_cancel, mul_one]
        _ = hsDist (φ j l * U j) (U j * φ j l) := hsDist_comm _ _
        _ = hsDist (φ j l * U j * (φ j l)⁻¹) (U j * φ j l * (φ j l)⁻¹) := (hsDist_mul_right _ _ _).symm
        _ = hsDist (φ j l * U j * (φ j l)⁻¹) (U j) := by rw [mul_assoc (U j), mul_inv_cancel, mul_one]
    rw [heq1, hsDist_eq_norm_div]
    have hvec : adIso (φ j l) (adIso (φ j u) (vc j)) - adIso (φ j u) (vc j) =
        (scale j : ℂ) • matToHS (((φ j l * U j * (φ j l)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
          (U j : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := by
      simp only [vc, map_smul, ← smul_sub]
      congr 1
    rw [hvec, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), div_eq_inv_mul]
  let w : G := u * c * u⁻¹
  have hw_inv : Tendsto (fun j => opDist (φ j w⁻¹) (U j)⁻¹) atTop (𝓝 0) := by
    have hlim : Tendsto (fun j => opDist (φ j w⁻¹) (φ j w)⁻¹ + opDist (φ j w) (U j)) atTop (𝓝 0) := by
      simpa using (hinv_op w).add hU_approx
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
    have h1 : opDist (φ j w⁻¹) (U j)⁻¹ ≤ opDist (φ j w⁻¹) (φ j w)⁻¹ + opDist (φ j w)⁻¹ (U j)⁻¹ := by
      unfold opDist
      have heq : ((φ j w⁻¹ : Matrix (Fin (d j)) (Fin (d j)) ℂ) - ((U j)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val) =
          ((φ j w⁻¹ : Matrix (Fin (d j)) (Fin (d j)) ℂ) - ((φ j w)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val) +
          (((φ j w)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val - ((U j)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val) := by abel
      rw [heq, map_add]; exact norm_add_le _ _
    have h2 : opDist (φ j w)⁻¹ (U j)⁻¹ = opDist (φ j w) (U j) := by
      unfold opDist
      have hstar : ((φ j w)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val - ((U j)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val =
          star ((φ j w : Matrix (Fin (d j)) (Fin (d j)) ℂ) - (U j : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := by
        rw [star_sub]; rfl
      rw [hstar, map_star]
      change ‖ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((φ j w : Matrix (Fin (d j)) (Fin (d j)) ℂ) - (U j : Matrix (Fin (d j)) (Fin (d j)) ℂ)))‖ = _
      exact ContinuousLinearMap.adjoint.norm_map _
    linarith
  have hlim_final : Tendsto (fun j =>
      opDist (φ j (w * l * w⁻¹ * l⁻¹)) (φ j (w * l * w⁻¹) * φ j l⁻¹) +
      (opDist (φ j (w * l * w⁻¹)) (φ j (w * l) * φ j w⁻¹) +
      (opDist (φ j (w * l)) (φ j w * φ j l) +
      (opDist (φ j w) (U j) +
      (opDist (φ j w⁻¹) (U j)⁻¹ +
      (opDist (φ j l⁻¹) (φ j l)⁻¹ +
       ‖adIso (φ j l) (adIso (φ j u) (vc j)) - adIso (φ j u) (vc j)‖)))))) atTop (𝓝 0) := by
    simpa [vc, scale] using (hmul (w * l * w⁻¹) l⁻¹).add ((hmul (w * l) w⁻¹).add ((hmul w l).add
      (hU_approx.add (hw_inv.add ((hinv_op l).add hcomm_l_u)))))
  refine squeeze_zero (fun _ => hhs_nonneg _ _) (fun j => ?_) hlim_final
  have h1 : hsDist (φ j (w * l * w⁻¹ * l⁻¹)) (φ j (w * l * w⁻¹) * φ j l⁻¹) ≤
      opDist (φ j (w * l * w⁻¹ * l⁻¹)) (φ j (w * l * w⁻¹) * φ j l⁻¹) := hsDist_le_opDist _ _
  have h2 : hsDist (φ j (w * l * w⁻¹) * φ j l⁻¹) (φ j (w * l) * φ j w⁻¹ * φ j l⁻¹) ≤
      opDist (φ j (w * l * w⁻¹)) (φ j (w * l) * φ j w⁻¹) := by
    rw [hsDist_mul_right]; exact hsDist_le_opDist _ _
  have h3 : hsDist (φ j (w * l) * φ j w⁻¹ * φ j l⁻¹) (φ j w * φ j l * φ j w⁻¹ * φ j l⁻¹) ≤
      opDist (φ j (w * l)) (φ j w * φ j l) := by
    rw [hsDist_mul_right, hsDist_mul_right]; exact hsDist_le_opDist _ _
  have h4 : hsDist (φ j w * φ j l * φ j w⁻¹ * φ j l⁻¹) (U j * φ j l * φ j w⁻¹ * φ j l⁻¹) ≤
      opDist (φ j w) (U j) := by
    rw [hsDist_mul_right, hsDist_mul_right, hsDist_mul_right]; exact hsDist_le_opDist _ _
  have h5 : hsDist (U j * φ j l * φ j w⁻¹ * φ j l⁻¹) (U j * φ j l * (U j)⁻¹ * φ j l⁻¹) ≤
      opDist (φ j w⁻¹) (U j)⁻¹ := by
    rw [hsDist_mul_right, hsDist_mul_left]; exact hsDist_le_opDist _ _
  have h6 : hsDist (U j * φ j l * (U j)⁻¹ * φ j l⁻¹) (U j * φ j l * (U j)⁻¹ * (φ j l)⁻¹) ≤
      opDist (φ j l⁻¹) (φ j l)⁻¹ := by
    rw [hsDist_mul_left]; exact hsDist_le_opDist _ _
  have h7 := hcomm_hs j
  have ht1 := hsDist_triangle (φ j (w * l * w⁻¹ * l⁻¹)) (φ j (w * l * w⁻¹) * φ j l⁻¹) 1
  have ht2 := hsDist_triangle (φ j (w * l * w⁻¹) * φ j l⁻¹) (φ j (w * l) * φ j w⁻¹ * φ j l⁻¹) 1
  have ht3 := hsDist_triangle (φ j (w * l) * φ j w⁻¹ * φ j l⁻¹) (φ j w * φ j l * φ j w⁻¹ * φ j l⁻¹) 1
  have ht4 := hsDist_triangle (φ j w * φ j l * φ j w⁻¹ * φ j l⁻¹) (U j * φ j l * φ j w⁻¹ * φ j l⁻¹) 1
  have ht5 := hsDist_triangle (U j * φ j l * φ j w⁻¹ * φ j l⁻¹) (U j * φ j l * (U j)⁻¹ * φ j l⁻¹) 1
  have ht6 := hsDist_triangle (U j * φ j l * (U j)⁻¹ * φ j l⁻¹) (U j * φ j l * (U j)⁻¹ * (φ j l)⁻¹) 1
  linarith

end
end Green100R2H2Proof

open Filter Finset Green100 Green100R2H2Proof
open scoped Topology

theorem OMA.solution : OMA.R_Green100_green_100_variants_operator_norm_R2.H2 := by
  classical
  intro G _ _ L hFH z hz d φ hone hmul
  -- 第一步：证明 φ j g⁻¹ 与 (φ j g)⁻¹ 在 opDist 下趋于 0
  have hinv_op : ∀ g : G, Tendsto (fun j => opDist (φ j g⁻¹) (φ j g)⁻¹) atTop (𝓝 0) := by
    intro g
    have h1 := hmul g g⁻¹
    rw [mul_inv_cancel] at h1
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) h1
    have hdiff : ((φ j g⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
        (((φ j g)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) =
        ((φ j g)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val *
          (((φ j g * φ j g⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
           ((φ j 1 : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := by
      rw [hone j, Matrix.mul_sub]
      have hcancel : ((φ j g)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val *
          ((φ j g * φ j g⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) =
          (φ j g⁻¹ : Matrix (Fin (d j)) (Fin (d j)) ℂ) := by
        change ((φ j g)⁻¹ * (φ j g * φ j g⁻¹) : Matrix.unitaryGroup (Fin (d j)) ℂ).val = _
        rw [inv_mul_cancel_left]
      rw [hcancel]; simp
    unfold opDist
    rw [hdiff, map_mul]
    set M₁ : Matrix (Fin (d j)) (Fin (d j)) ℂ := ((φ j g)⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ).val
    set M₂ : Matrix (Fin (d j)) (Fin (d j)) ℂ :=
      ((φ j g * φ j g⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
      ((φ j 1 : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ)
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M₁ * Matrix.toEuclideanCLM (𝕜 := ℂ) M₂‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M₁‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M₂‖ := norm_mul_le _ _
      _ ≤ 1 * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M₂‖ :=
          mul_le_mul_of_nonneg_right (unitary_toEuclideanCLM_norm_le (φ j g)⁻¹) (norm_nonneg _)
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
            (((φ j 1 : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
             ((φ j g * φ j g⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ))‖ := by
          rw [one_mul]; simp only [M₂, map_sub, norm_sub_rev]
  -- 第二步：证明 {g | hsDist (φ j g) 1 → 0} 是 G 的正规子群
  have hhs_nonneg : ∀ {n : ℕ} (u v : Matrix.unitaryGroup (Fin n) ℂ), 0 ≤ hsDist u v := fun _ _ =>
    Real.sqrt_nonneg _
  let N : Subgroup G :=
    { carrier := {g : G | Tendsto (fun j => hsDist (φ j g) 1) atTop (𝓝 0)}
      one_mem' := by
        change Tendsto (fun j => hsDist (φ j 1) 1) atTop (𝓝 0)
        simp [hone, hsDist]
      mul_mem' := fun {a b} ha hb => by
        change Tendsto (fun j => hsDist (φ j (a * b)) 1) atTop (𝓝 0)
        have hlim : Tendsto (fun j => opDist (φ j (a * b)) (φ j a * φ j b) +
            (hsDist (φ j b) 1 + hsDist (φ j a) 1)) atTop (𝓝 0) := by
          simpa using (hmul a b).add (hb.add ha)
        refine squeeze_zero (fun _ => hhs_nonneg _ _) (fun j => ?_) hlim
        calc hsDist (φ j (a * b)) 1
            ≤ hsDist (φ j (a * b)) (φ j a * φ j b) + hsDist (φ j a * φ j b) 1 :=
              hsDist_triangle _ _ _
          _ ≤ opDist (φ j (a * b)) (φ j a * φ j b) +
              (hsDist (φ j a * φ j b) (φ j a) + hsDist (φ j a) 1) :=
              add_le_add (hsDist_le_opDist _ _) (hsDist_triangle _ _ _)
          _ = opDist (φ j (a * b)) (φ j a * φ j b) + (hsDist (φ j b) 1 + hsDist (φ j a) 1) := by
              congr 1; congr 1
              simpa [mul_one] using hsDist_mul_left (φ j a) (φ j b) 1
      inv_mem' := fun {a} ha => by
        change Tendsto (fun j => hsDist (φ j a⁻¹) 1) atTop (𝓝 0)
        have hlim : Tendsto (fun j => opDist (φ j a⁻¹) (φ j a)⁻¹ + hsDist (φ j a) 1) atTop (𝓝 0) := by
          simpa using (hinv_op a).add ha
        refine squeeze_zero (fun _ => hhs_nonneg _ _) (fun j => ?_) hlim
        calc hsDist (φ j a⁻¹) 1
            ≤ hsDist (φ j a⁻¹) (φ j a)⁻¹ + hsDist (φ j a)⁻¹ 1 := hsDist_triangle _ _ _
          _ ≤ opDist (φ j a⁻¹) (φ j a)⁻¹ + hsDist (φ j a) 1 := by
              refine add_le_add (hsDist_le_opDist _ _) ?_
              have heq : hsDist (φ j a)⁻¹ 1 = hsDist (φ j a) 1 := by
                rw [← hsDist_mul_left (φ j a) (φ j a)⁻¹ 1, mul_inv_cancel, mul_one, hsDist_comm]
              exact heq.le }
  have hN_normal : N.Normal := by
    refine ⟨fun a ha g => ?_⟩
    change Tendsto (fun j => hsDist (φ j (g * a * g⁻¹)) 1) atTop (𝓝 0)
    have hlim : Tendsto (fun j => opDist (φ j (g * a * g⁻¹)) (φ j (g * a) * φ j g⁻¹) +
        (opDist (φ j (g * a)) (φ j g * φ j a) +
          (opDist (φ j g⁻¹) (φ j g)⁻¹ + hsDist (φ j a) 1))) atTop (𝓝 0) := by
      simpa using (hmul (g * a) g⁻¹).add ((hmul g a).add ((hinv_op g).add ha))
    refine squeeze_zero (fun _ => hhs_nonneg _ _) (fun j => ?_) hlim
    have hstep1 : hsDist (φ j (g * a * g⁻¹)) (φ j (g * a) * φ j g⁻¹) ≤
        opDist (φ j (g * a * g⁻¹)) (φ j (g * a) * φ j g⁻¹) := hsDist_le_opDist _ _
    have hstep2 : hsDist (φ j (g * a) * φ j g⁻¹) (φ j g * φ j a * φ j g⁻¹) ≤
        opDist (φ j (g * a)) (φ j g * φ j a) := by
      rw [hsDist_mul_right]; exact hsDist_le_opDist _ _
    have hstep3 : hsDist (φ j g * φ j a * φ j g⁻¹) (φ j g * φ j a * (φ j g)⁻¹) ≤
        opDist (φ j g⁻¹) (φ j g)⁻¹ := by
      rw [hsDist_mul_left]; exact hsDist_le_opDist _ _
    have hstep4 : hsDist (φ j g * φ j a * (φ j g)⁻¹) 1 = hsDist (φ j a) 1 := by
      calc hsDist (φ j g * φ j a * (φ j g)⁻¹) 1
          = hsDist (φ j g * φ j a * (φ j g)⁻¹) (φ j g * 1 * (φ j g)⁻¹) := by simp
        _ = hsDist (φ j g * φ j a) (φ j g * 1) := hsDist_mul_right _ _ _
        _ = hsDist (φ j a) 1 := hsDist_mul_left _ _ _
    have htri1 := hsDist_triangle (φ j (g * a * g⁻¹)) (φ j (g * a) * φ j g⁻¹) 1
    have htri2 := hsDist_triangle (φ j (g * a) * φ j g⁻¹) (φ j g * φ j a * φ j g⁻¹) 1
    have htri3 := hsDist_triangle (φ j g * φ j a * φ j g⁻¹) (φ j g * φ j a * (φ j g)⁻¹) 1
    linarith
  -- 只需证明每个生成元 x ∈ N
  suffices hgen : ∀ x ∈ {x : G | ∃ u c l : G, l ∈ L ∧
      (∀ a ∈ L, u * a * u⁻¹ ∈ L) ∧ (∀ a ∈ L, Commute c a) ∧
      x = (u * c * u⁻¹) * l * (u * c * u⁻¹)⁻¹ * l⁻¹}, x ∈ N by
    exact (Subgroup.normalClosure_le_normal hgen) hz
  rintro x ⟨u, c, l, hlL, hu_sub, hc_comm, rfl⟩
  -- 第三步：构造共轭群同态 σ : G →* OpQuot d 及其在所有子列超滤子空间上的酉表示
  let adSeq : G → BddOp d := fun g =>
    ⟨fun j => (adIso (φ j g)).toLinearIsometry.toContinuousLinearMap,
     ⟨1, fun j => LinearIsometry.norm_toContinuousLinearMap_le _⟩⟩
  let σFun : G → OpQuot d := fun g => OpQuot.mk (adSeq g)
  have hσ_mul : ∀ a b : G, σFun (a * b) = σFun a * σFun b := by
    intro a b
    apply OpQuot.sound
    change Tendsto (fun j => ‖(adIso (φ j (a * b))).toLinearIsometry.toContinuousLinearMap -
      (adIso (φ j a)).toLinearIsometry.toContinuousLinearMap *
        (adIso (φ j b)).toLinearIsometry.toContinuousLinearMap‖) atTop (𝓝 0)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using (hmul a b).const_mul 2)
    rw [← adIso_mul]
    exact adIso_diff_le (φ j (a * b)) (φ j a * φ j b)
  have hσ_one : σFun 1 = 1 := by
    apply congrArg OpQuot.mk
    apply BddOp.ext; intro j
    change (adIso (φ j 1)).toLinearIsometry.toContinuousLinearMap = 1
    rw [hone j]
    ext v ⟨i, k⟩
    simp [adIso, matToHS, hsToMat]
  let σ : G →* OpQuot d := ⟨⟨σFun, hσ_one⟩, hσ_mul⟩
  -- 对每个严格递增子列 sub，诱导 L 在 UltraHilb (d ∘ sub) 上的酉表示 ρ_sub
  have hultra_iso : ∀ (sub : ℕ → ℕ) (hsub : StrictMono sub) (g : G),
      ∀ v : UltraHilb (d ∘ sub), ‖ultraHom sub hsub (σ g) v‖ = ‖v‖ := by
    intro sub hsub g
    have hclosed : IsClosed {v : UltraHilb (d ∘ sub) | ‖ultraHom sub hsub (σ g) v‖ = ‖v‖} :=
      isClosed_eq ((ultraHom sub hsub (σ g)).continuous.norm) continuous_norm
    have hsub_rng : Set.range ((↑) : BddVec (d ∘ sub) → UltraHilb (d ∘ sub)) ⊆
        {v : UltraHilb (d ∘ sub) | ‖ultraHom sub hsub (σ g) v‖ = ‖v‖} := by
      rintro _ ⟨v, rfl⟩
      change ‖ultraOp _ (v : UltraHilb (d ∘ sub))‖ = ‖(v : UltraHilb (d ∘ sub))‖
      rw [ultraOp_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
        BddVec.norm_eq_limUnder, BddVec.norm_eq_limUnder]
      congr 1; ext k
      exact (adIso (φ (sub k) g)).norm_map (v.val k)
    have hcl := closure_minimal hsub_rng hclosed
    rw [UniformSpace.Completion.denseRange_coe.closure_eq] at hcl
    exact fun v => hcl (Set.mem_univ v)
  let ρSub : ∀ (sub : ℕ → ℕ) (hsub : StrictMono sub),
      L →* UltraHilb (d ∘ sub) ≃ₗᵢ[ℂ] UltraHilb (d ∘ sub) := fun sub hsub =>
    { toFun := fun a =>
        { toLinearMap := (ultraHom sub hsub (σ (a : G))).toLinearMap
          invFun := ultraHom sub hsub (σ (a⁻¹ : G))
          left_inv := fun v => by
            change (ultraHom sub hsub (σ (a⁻¹ : G)) * ultraHom sub hsub (σ (a : G))) v = v
            rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]; rfl
          right_inv := fun v => by
            change (ultraHom sub hsub (σ (a : G)) * ultraHom sub hsub (σ (a⁻¹ : G))) v = v
            rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]; rfl
          norm_map' := hultra_iso sub hsub (a : G) }
      map_one' := by
        ext v
        change ultraHom sub hsub (σ 1) v = v
        rw [map_one, map_one]; rfl
      map_mul' := fun a b => by
        ext v
        change ultraHom sub hsub (σ ((a : G) * (b : G))) v =
          (ultraHom sub hsub (σ (a : G)) * ultraHom sub hsub (σ (b : G))) v
        rw [map_mul, map_mul] }
  -- 第四步：用 Property (FH) 构造 Kazhdan 幂等元 p = lim S_F^m ∈ OpQuot d，并由直接有限性证 p = q
  obtain ⟨F, ε, hε, hF_one, hF_symm, hKaz⟩ := property_T_of_FH hFH
  obtain ⟨δ, hδ_pos, hδ_half, hpow_bnds⟩ := kazhdan_power_bounds F ε hε hF_one hF_symm hKaz
  let T_F : OpQuot d := ((F.card : ℂ)⁻¹) • ∑ a ∈ F, σ (a : G)
  let S_F : OpQuot d := ((2 : ℂ)⁻¹) • (1 + T_F)
  have hS_hom : ∀ (sub : ℕ → ℕ) (hsub : StrictMono sub),
      ultraHom sub hsub S_F =
        ((2 : ℂ)⁻¹) • (1 + ((F.card : ℂ)⁻¹) • ∑ a ∈ F,
          (ρSub sub hsub a).toLinearIsometry.toContinuousLinearMap) := by
    intro sub hsub
    simp only [S_F, T_F, map_smul, map_add, map_one, map_sum]
    rfl
  have h1δ : 0 ≤ 1 - δ := by linarith
  have hSF_cauchy_bnd : ∀ m k : ℕ, ‖S_F ^ (m + k) - S_F ^ m‖ ≤ 2 * (1 - δ) ^ m := by
    intro m k
    refine norm_le_of_ultraHom_le _ (by positivity) fun sub hsub => ?_
    rw [map_sub, map_pow, map_pow, hS_hom sub hsub]
    exact (hpow_bnds (UltraHilb (d ∘ sub)) (ρSub sub hsub)).1 m k
  have hSF_left_bnd : ∀ (a : L) (m : ℕ), ‖σ (a : G) * S_F ^ m - S_F ^ m‖ ≤ 2 * (1 - δ) ^ m := by
    intro a m
    refine norm_le_of_ultraHom_le _ (by positivity) fun sub hsub => ?_
    rw [map_sub, map_mul, map_pow, hS_hom sub hsub]
    exact (hpow_bnds (UltraHilb (d ∘ sub)) (ρSub sub hsub)).2.1 a m
  have hSF_right_bnd : ∀ (a : L) (m : ℕ), ‖S_F ^ m * σ (a : G) - S_F ^ m‖ ≤ 2 * (1 - δ) ^ m := by
    intro a m
    refine norm_le_of_ultraHom_le _ (by positivity) fun sub hsub => ?_
    rw [map_sub, map_mul, map_pow, hS_hom sub hsub]
    exact (hpow_bnds (UltraHilb (d ∘ sub)) (ρSub sub hsub)).2.2 a m
  have h1δ_tend0 : Tendsto (fun m : ℕ => 2 * (1 - δ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1δ (by linarith : 1 - δ < 1)).const_mul 2
  have hSF_cauchy : CauchySeq (fun m : ℕ => S_F ^ m) := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp h1δ_tend0) η hη
    refine ⟨M, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    have hltM := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hltM
    by_cases hmk : m ≤ k
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmk
      have h1 : ‖S_F ^ m - S_F ^ (m + r)‖ = ‖S_F ^ (m + r) - S_F ^ m‖ := norm_sub_rev _ _
      rw [h1]
      have hpow_le : (1 - δ) ^ m ≤ (1 - δ) ^ M := pow_le_pow_of_le_one h1δ (by linarith) hm
      have hle : ‖S_F ^ (m + r) - S_F ^ m‖ ≤ 2 * (1 - δ) ^ M := by linarith [hSF_cauchy_bnd m r]
      exact lt_of_le_of_lt hle hltM
    · have hkm : k ≤ m := le_of_not_ge hmk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
      have hpow_le : (1 - δ) ^ k ≤ (1 - δ) ^ M := pow_le_pow_of_le_one h1δ (by linarith) hk
      have hle : ‖S_F ^ (k + r) - S_F ^ k‖ ≤ 2 * (1 - δ) ^ M := by linarith [hSF_cauchy_bnd k r]
      exact lt_of_le_of_lt hle hltM
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hSF_cauchy
  have hpp : p * p = p := by
    have h1 : Tendsto (fun m => S_F ^ m * S_F ^ m) atTop (𝓝 (p * p)) := hp_lim.mul hp_lim
    have h2 : Tendsto (fun m => S_F ^ (2 * m)) atTop (𝓝 p) :=
      hp_lim.comp (tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩))
    have heq : (fun m => S_F ^ m * S_F ^ m) = fun m => S_F ^ (2 * m) := by
      ext m; rw [← pow_add, two_mul]
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hp_left : ∀ a : L, σ (a : G) * p = p := by
    intro a
    have h1 : Tendsto (fun m => σ (a : G) * S_F ^ m - S_F ^ m) atTop (𝓝 (σ (a : G) * p - p)) :=
      (tendsto_const_nhds.mul hp_lim).sub hp_lim
    have h2 : Tendsto (fun m => σ (a : G) * S_F ^ m - S_F ^ m) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (hSF_left_bnd a) h1δ_tend0)
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  have hp_right : ∀ a : L, p * σ (a : G) = p := by
    intro a
    have h1 : Tendsto (fun m => S_F ^ m * σ (a : G) - S_F ^ m) atTop (𝓝 (p * σ (a : G) - p)) :=
      (hp_lim.mul tendsto_const_nhds).sub hp_lim
    have h2 : Tendsto (fun m => S_F ^ m * σ (a : G) - S_F ^ m) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (hSF_right_bnd a) h1δ_tend0)
    exact sub_eq_zero.mp (tendsto_nhds_unique h1 h2)
  -- 令 q := σ u * p * σ u⁻¹，验证 p * q = p, q * p = p，从而 p = q
  let σu : (OpQuot d)ˣ :=
    ⟨σ u, σ u⁻¹, by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
  let q : OpQuot d := (σu : OpQuot d) * p * (↑σu⁻¹ : OpQuot d)
  have hSF_conj_p_right : ∀ m : ℕ, ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d)) * p = p := by
    intro m
    have hT_p : ((σu : OpQuot d) * T_F * (↑σu⁻¹ : OpQuot d)) * p = p := by
      simp only [T_F, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul]
      have hterm : ∀ a ∈ F, (σu : OpQuot d) * σ (a : G) * (↑σu⁻¹ : OpQuot d) * p = p := by
        intro a _
        have heq : (σu : OpQuot d) * σ (a : G) * (↑σu⁻¹ : OpQuot d) = σ (u * (a : G) * u⁻¹) := by
          change σ u * σ (a : G) * σ u⁻¹ = _; rw [← map_mul, ← map_mul]
        rw [heq]
        exact hp_left ⟨u * (a : G) * u⁻¹, hu_sub (a : G) a.2⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast (Finset.card_pos.mpr ⟨1, hF_one⟩).ne'), one_smul]
    have hS_p : ((σu : OpQuot d) * S_F * (↑σu⁻¹ : OpQuot d)) * p = p := by
      simp only [S_F, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one]
      have hu1 : (σu : OpQuot d) * (↑σu⁻¹ : OpQuot d) = 1 := Units.mul_inv σu
      rw [hu1, one_mul, hT_p, ← two_smul ℂ p, smul_smul,
        inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
    induction m with
    | zero =>
      simp only [pow_zero, mul_one]
      rw [Units.mul_inv, one_mul]
    | succ m ih =>
      have hsplit : (σu : OpQuot d) * S_F ^ (m + 1) * (↑σu⁻¹ : OpQuot d) =
          ((σu : OpQuot d) * S_F * (↑σu⁻¹ : OpQuot d)) * ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d)) := by
        calc (σu : OpQuot d) * S_F ^ (m + 1) * (↑σu⁻¹ : OpQuot d)
            = (σu : OpQuot d) * (S_F * 1 * S_F ^ m) * (↑σu⁻¹ : OpQuot d) := by rw [pow_succ', mul_one]
          _ = (σu : OpQuot d) * (S_F * ((↑σu⁻¹ : OpQuot d) * (σu : OpQuot d)) * S_F ^ m) * (↑σu⁻¹ : OpQuot d) := by
              rw [Units.inv_mul]
          _ = ((σu : OpQuot d) * S_F * (↑σu⁻¹ : OpQuot d)) * ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d)) := by
              simp only [mul_assoc]
      rw [hsplit, mul_assoc, ih, hS_p]
  have hSF_conj_p_left : ∀ m : ℕ, p * ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d)) = p := by
    intro m
    have hT_p : p * ((σu : OpQuot d) * T_F * (↑σu⁻¹ : OpQuot d)) = p := by
      simp only [T_F, smul_mul_assoc, mul_smul_comm, Finset.mul_sum, Finset.sum_mul]
      have hterm : ∀ a ∈ F, p * ((σu : OpQuot d) * σ (a : G) * (↑σu⁻¹ : OpQuot d)) = p := by
        intro a _
        have heq : (σu : OpQuot d) * σ (a : G) * (↑σu⁻¹ : OpQuot d) = σ (u * (a : G) * u⁻¹) := by
          change σ u * σ (a : G) * σ u⁻¹ = _; rw [← map_mul, ← map_mul]
        rw [heq]
        exact hp_right ⟨u * (a : G) * u⁻¹, hu_sub (a : G) a.2⟩
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ (by exact_mod_cast (Finset.card_pos.mpr ⟨1, hF_one⟩).ne'), one_smul]
    have hS_p : p * ((σu : OpQuot d) * S_F * (↑σu⁻¹ : OpQuot d)) = p := by
      simp only [S_F, smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_one]
      have hu1 : (σu : OpQuot d) * (↑σu⁻¹ : OpQuot d) = 1 := Units.mul_inv σu
      rw [hu1, mul_one, hT_p, ← two_smul ℂ p, smul_smul,
        inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul]
    induction m with
    | zero =>
      simp only [pow_zero, mul_one]
      rw [Units.mul_inv, mul_one]
    | succ m ih =>
      have hsplit : (σu : OpQuot d) * S_F ^ (m + 1) * (↑σu⁻¹ : OpQuot d) =
          ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d)) * ((σu : OpQuot d) * S_F * (↑σu⁻¹ : OpQuot d)) := by
        calc (σu : OpQuot d) * S_F ^ (m + 1) * (↑σu⁻¹ : OpQuot d)
            = (σu : OpQuot d) * (S_F ^ m * 1 * S_F) * (↑σu⁻¹ : OpQuot d) := by rw [pow_succ, mul_one]
          _ = (σu : OpQuot d) * (S_F ^ m * ((↑σu⁻¹ : OpQuot d) * (σu : OpQuot d)) * S_F) * (↑σu⁻¹ : OpQuot d) := by
              rw [Units.inv_mul]
          _ = ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d)) * ((σu : OpQuot d) * S_F * (↑σu⁻¹ : OpQuot d)) := by
              simp only [mul_assoc]
      rw [hsplit, ← mul_assoc, ih, hS_p]
  have hqp : q * p = p := by
    have h1 : Tendsto (fun m => ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d)) * p) atTop (𝓝 (q * p)) :=
      ((tendsto_const_nhds.mul hp_lim).mul tendsto_const_nhds).mul tendsto_const_nhds
    have h2 : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
    have heq : (fun m => ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d)) * p) = fun _ => p :=
      funext hSF_conj_p_right
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hpq : p * q = p := by
    have h1 : Tendsto (fun m => p * ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d))) atTop (𝓝 (p * q)) :=
      tendsto_const_nhds.mul ((tendsto_const_nhds.mul hp_lim).mul tendsto_const_nhds)
    have h2 : Tendsto (fun _ : ℕ => p) atTop (𝓝 p) := tendsto_const_nhds
    have heq : (fun m => p * ((σu : OpQuot d) * S_F ^ m * (↑σu⁻¹ : OpQuot d))) = fun _ => p :=
      funext hSF_conj_p_left
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hp_eq_q : p = q := OpQuot.idempotent_cancel p q σu hpp hpq hqp rfl
  -- 第五步：将 p = q 作用到归一化 HS 向量 v_c j，导出 hsDist (φ j ((u*c*u⁻¹)*l*(u*c*u⁻¹)⁻¹*l⁻¹)) 1 → 0
  obtain ⟨pSeq, hpSeq⟩ := OpQuot.exists_rep p
  -- 定义归一化矩阵向量 v_c j := (√(d j))⁻¹ • matToHS (φ j c)
  let scale : ∀ j : ℕ, ℝ := fun j => (Real.sqrt (d j))⁻¹
  let vc : ∀ j : ℕ, MatHS (d j) := fun j =>
    (scale j : ℂ) • matToHS (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ)
  have hvc_norm : ∀ j : ℕ, ‖vc j‖ ≤ 1 := by
    intro j
    by_cases hd0 : d j = 0
    · simp only [vc, scale, hd0, Nat.cast_zero, Real.sqrt_zero, inv_zero, Complex.ofReal_zero,
        zero_smul, norm_zero, zero_le_one]
    · have hdj : (0 : ℝ) < d j := by exact_mod_cast Nat.pos_of_ne_zero hd0
      have h1 : ‖matToHS (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ)‖ = Real.sqrt (d j) := by
        have hsq : ‖matToHS (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ)‖ ^ 2 = d j := by
          have hmul1 : (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ) = (φ j c : Matrix _ _ ℂ) * 1 :=
            (Matrix.mul_one _).symm
          rw [hmul1, norm_matToHS_unitary_left, matToHS_norm_sq]
          have hrow : ∀ i : Fin (d j), ∑ k : Fin (d j), ‖(1 : Matrix (Fin (d j)) (Fin (d j)) ℂ) i k‖ ^ 2 = 1 := by
            intro i
            rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Matrix.one_apply_ne (Ne.symm hki)]
            · intro h; exact absurd (Finset.mem_univ i) h
          simp [hrow]
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), h1,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hdj).ne']
  -- 由 Commute c a，对所有 a ∈ L 有 ‖adIso (φ j a) (vc j) - vc j‖ → 0
  have hvc_comm : ∀ a : L, Tendsto (fun j => ‖adIso (φ j (a : G)) (vc j) - vc j‖) atTop (𝓝 0) := by
    intro a
    have hca : (a : G) * c = c * (a : G) := (hc_comm (a : G) a.2).symm
    have hlim : Tendsto (fun j => opDist (φ j ((a : G) * c)) (φ j (a : G) * φ j c) +
        opDist (φ j (c * (a : G))) (φ j c * φ j (a : G))) atTop (𝓝 0) := by
      simpa using (hmul (a : G) c).add (hmul c (a : G))
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
    have heq_norm : ‖adIso (φ j (a : G)) (vc j) - vc j‖ =
        hsDist (φ j (a : G) * φ j c) (φ j c * φ j (a : G)) := by
      rw [← hsDist_mul_right _ _ (φ j (a : G))⁻¹, hsDist_eq_norm_div]
      have h1 : ((φ j c * φ j (a : G) * (φ j (a : G))⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) =
          (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ) := by simp
      have h2 : adIso (φ j (a : G)) (vc j) - vc j =
          (scale j : ℂ) • matToHS (((φ j (a : G) * φ j c * (φ j (a : G))⁻¹ : Matrix.unitaryGroup (Fin (d j)) ℂ) : Matrix (Fin (d j)) (Fin (d j)) ℂ) -
            (φ j c : Matrix (Fin (d j)) (Fin (d j)) ℂ)) := by
        simp only [vc, map_smul, ← smul_sub]
        congr 1
      rw [h2, norm_smul, Complex.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
        h1, div_eq_inv_mul]
    rw [heq_norm]
    calc hsDist (φ j (a : G) * φ j c) (φ j c * φ j (a : G))
        ≤ hsDist (φ j (a : G) * φ j c) (φ j ((a : G) * c)) +
          hsDist (φ j (c * (a : G))) (φ j c * φ j (a : G)) := by
          rw [← hca]; exact hsDist_triangle _ _ _
      _ ≤ opDist (φ j ((a : G) * c)) (φ j (a : G) * φ j c) +
          opDist (φ j (c * (a : G))) (φ j c * φ j (a : G)) := by
          rw [hsDist_comm (φ j (a : G) * φ j c)]
          exact add_le_add (hsDist_le_opDist _ _) (hsDist_le_opDist _ _)
  -- 进而 ‖pSeq.val j (vc j) - vc j‖ → 0
  let TSeq : BddOp d :=
    ⟨fun j => ((F.card : ℂ)⁻¹) • ∑ a ∈ F, (adSeq (a : G)).val j,
     ⟨1, fun j => by
       refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
       rw [one_mul]; simp only [smul_apply, _root_.sum_apply]
       rw [norm_smul, norm_inv, Complex.norm_natCast]
       have hF_pos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr ⟨1, hF_one⟩
       calc (F.card : ℝ)⁻¹ * ‖∑ a ∈ F, (adIso (φ j (a : G))) v‖
           ≤ (F.card : ℝ)⁻¹ * ∑ a ∈ F, ‖(adIso (φ j (a : G))) v‖ :=
             mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hF_pos.le)
         _ = (F.card : ℝ)⁻¹ * ∑ _a ∈ F, ‖v‖ := by
             congr 1; refine Finset.sum_congr rfl fun a _ => (adIso (φ j (a : G))).norm_map v
         _ = ‖v‖ := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hF_pos.ne']⟩⟩
  let SSeq : BddOp d := ((2 : ℂ)⁻¹) • (1 + TSeq)
  have hS1_norm : ∀ j, ‖SSeq.val j‖ ≤ 1 := by
    intro j
    have hT1 : ‖TSeq.val j‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [one_mul]; simp only [TSeq, smul_apply, _root_.sum_apply]
      rw [norm_smul, norm_inv, Complex.norm_natCast]
      have hF_pos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr ⟨1, hF_one⟩
      calc (F.card : ℝ)⁻¹ * ‖∑ a ∈ F, (adIso (φ j (a : G))) v‖
          ≤ (F.card : ℝ)⁻¹ * ∑ a ∈ F, ‖(adIso (φ j (a : G))) v‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hF_pos.le)
        _ = (F.card : ℝ)⁻¹ * ∑ _a ∈ F, ‖v‖ := by
            congr 1; refine Finset.sum_congr rfl fun a _ => (adIso (φ j (a : G))).norm_map v
        _ = ‖v‖ := by rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hF_pos.ne']
    change ‖((2 : ℂ)⁻¹) • ((1 : HOp d j) + TSeq.val j)‖ ≤ 1
    rw [norm_smul, norm_inv]
    have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2c]
    have h1le : ‖(1 : HOp d j)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hadd := (norm_add_le (1 : HOp d j) (TSeq.val j)).trans (add_le_add h1le hT1)
    linarith
  have hSSeq_pow_norm : ∀ m j, ‖(SSeq.val j) ^ m‖ ≤ 1 := by
    intro m j
    cases m with
    | zero => exact ContinuousLinearMap.norm_id_le
    | succ m => exact (norm_pow_le' _ (Nat.succ_pos m)).trans (pow_le_one₀ (norm_nonneg _) (hS1_norm j))
  let sumOp : Finset L → BddOp d := fun s =>
    ⟨fun j => ∑ a ∈ s, (adSeq (a : G)).val j,
     ⟨s.card, fun j => (norm_sum_le _ _).trans (by
       calc ∑ a ∈ s, ‖(adSeq (a : G)).val j‖ ≤ ∑ _a ∈ s, (1 : ℝ) :=
             Finset.sum_le_sum fun a _ => LinearIsometry.norm_toContinuousLinearMap_le _
         _ = s.card := by simp)⟩⟩
  have hSSeq_mk : OpQuot.mk SSeq = S_F := by
    have hT_mk : OpQuot.mk TSeq = T_F := by
      have hsum_mk : ∀ s : Finset L, OpQuot.mk (sumOp s) = ∑ a ∈ s, σ (a : G) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have heq : sumOp ∅ = 0 := BddOp.ext fun j => by simp [sumOp]
          rw [heq, Finset.sum_empty]; rfl
        | insert a s has ih =>
          have heq : sumOp (insert a s) = adSeq (a : G) + sumOp s :=
            BddOp.ext fun j => by simp [sumOp, Finset.sum_insert has]
          rw [heq, ← OpQuot.mk_add, ih, Finset.sum_insert has]; rfl
      have hTeq : TSeq = ((F.card : ℂ)⁻¹) • sumOp F := BddOp.ext fun j => rfl
      rw [hTeq, ← OpQuot.mk_smul, hsum_mk F]
    change OpQuot.mk (((2 : ℂ)⁻¹) • (1 + TSeq)) = ((2 : ℂ)⁻¹) • (1 + T_F)
    rw [← OpQuot.mk_smul, ← OpQuot.mk_add, OpQuot.mk_one, hT_mk]
  let SSeqPow : ℕ → BddOp d := fun m => ⟨fun j => (SSeq.val j) ^ m, ⟨1, hSSeq_pow_norm m⟩⟩
  have hSSeq_pow_mk : ∀ m : ℕ, OpQuot.mk (SSeqPow m) = S_F ^ m := by
    intro m
    induction m with
    | zero =>
      have heq : SSeqPow 0 = 1 := BddOp.ext fun j => by simp [SSeqPow]
      rw [heq, pow_zero]; exact OpQuot.mk_one
    | succ m ih =>
      have heq : SSeqPow (m + 1) = SSeqPow m * SSeq := BddOp.ext fun j => by simp [SSeqPow, pow_succ]
      rw [heq, ← OpQuot.mk_mul, ih, hSSeq_mk, pow_succ]
  have hSSeq_vc : ∀ m : ℕ, Tendsto (fun j => ‖((SSeq.val j) ^ m) (vc j) - vc j‖) atTop (𝓝 0) := by
    have hS1_vc : Tendsto (fun j => ‖SSeq.val j (vc j) - vc j‖) atTop (𝓝 0) := by
      have hT1_vc : Tendsto (fun j => ‖TSeq.val j (vc j) - vc j‖) atTop (𝓝 0) := by
        have hsum_lim : Tendsto (fun j => (F.card : ℝ)⁻¹ * ∑ a ∈ F, ‖adIso (φ j (a : G)) (vc j) - vc j‖)
            atTop (𝓝 0) := by
          have h0 : Tendsto (fun j => ∑ a ∈ F, ‖adIso (φ j (a : G)) (vc j) - vc j‖) atTop (𝓝 0) := by
            simpa using tendsto_finsetSum F fun a _ => hvc_comm a
          simpa using h0.const_mul (F.card : ℝ)⁻¹
        refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hsum_lim
        have hF_pos : (0 : ℝ) < F.card := by exact_mod_cast Finset.card_pos.mpr ⟨1, hF_one⟩
        have hF_neC : (F.card : ℂ) ≠ 0 := by exact_mod_cast hF_pos.ne'
        have heq : TSeq.val j (vc j) - vc j =
            ((F.card : ℂ)⁻¹) • ∑ a ∈ F, (adIso (φ j (a : G)) (vc j) - vc j) := by
          simp only [TSeq, smul_apply, _root_.sum_apply, Finset.sum_sub_distrib, Finset.sum_const,
            smul_sub, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hF_neC, one_smul]
          rfl
        rw [heq, norm_smul, norm_inv, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hF_pos.le)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa using hT1_vc.const_mul (2 : ℝ)⁻¹)
      have heq : SSeq.val j (vc j) - vc j = ((2 : ℂ)⁻¹) • (TSeq.val j (vc j) - vc j) := by
        change ((2 : ℂ)⁻¹) • (vc j + TSeq.val j (vc j)) - vc j = _
        rw [smul_add, smul_sub]
        have h2v : ((2 : ℂ)⁻¹) • vc j + ((2 : ℂ)⁻¹) • vc j = vc j := by
          rw [← add_smul]; norm_num
        calc ((2 : ℂ)⁻¹) • vc j + ((2 : ℂ)⁻¹) • TSeq.val j (vc j) - vc j
            = ((2 : ℂ)⁻¹) • vc j + ((2 : ℂ)⁻¹) • TSeq.val j (vc j) -
                (((2 : ℂ)⁻¹) • vc j + ((2 : ℂ)⁻¹) • vc j) := by rw [h2v]
          _ = ((2 : ℂ)⁻¹) • TSeq.val j (vc j) - ((2 : ℂ)⁻¹) • vc j := by abel
      rw [heq, norm_smul, norm_inv]
      have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2c]
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) (by simpa only [add_zero] using ih.add hS1_vc)
      have heq : ((SSeq.val j) ^ (m + 1)) (vc j) - vc j =
          ((SSeq.val j) ^ m) (SSeq.val j (vc j) - vc j) + (((SSeq.val j) ^ m) (vc j) - vc j) := by
        rw [pow_succ, mul_apply_eq_comp, map_sub]; abel
      rw [heq]
      have hpow1 : ‖(SSeq.val j) ^ m‖ ≤ 1 := hSSeq_pow_norm m j
      have hna := norm_add_le (((SSeq.val j) ^ m) (SSeq.val j (vc j) - vc j)) (((SSeq.val j) ^ m) (vc j) - vc j)
      have h1 : ‖((SSeq.val j) ^ m) (SSeq.val j (vc j) - vc j)‖ ≤ ‖SSeq.val j (vc j) - vc j‖ :=
        (((SSeq.val j) ^ m).le_opNorm _).trans
          ((mul_le_mul_of_nonneg_right hpow1 (norm_nonneg _)).trans (by rw [one_mul]))
      exact hna.trans (by rw [add_comm]; exact add_le_add le_rfl h1)
  have hp_vc : Tendsto (fun j => ‖pSeq.val j (vc j) - vc j‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hp_lim) (η / 3) (by linarith)
    have hdist_m : ‖p - S_F ^ m‖ < η / 3 := by
      have := hm m le_rfl
      rwa [dist_comm, dist_eq_norm] at this
    have hdiff_ev : ∀ᶠ j in atTop, ‖pSeq.val j - (SSeq.val j) ^ m‖ < η / 3 := by
      have hlt : BddOp.opNorm (pSeq - SSeqPow m) < η / 3 := by
        rw [← OpQuot.norm_mk, ← OpQuot.mk_sub, hpSeq, hSSeq_pow_mk m]
        exact hdist_m
      simpa [BddOp.sub_val, SSeqPow] using BddOp.eventually_lt_of_opNorm_lt hlt
    have hsm_ev : ∀ᶠ j in atTop, ‖((SSeq.val j) ^ m) (vc j) - vc j‖ < η / 3 := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hSSeq_vc m)) (η / 3) (by linarith)
      refine eventually_atTop.mpr ⟨N, fun j hj => ?_⟩
      have := hN j hj
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hdiff_ev.and hsm_ev)
    refine ⟨N, fun j hj => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    obtain ⟨h1, h2⟩ := hN j hj
    have htri : ‖pSeq.val j (vc j) - vc j‖ ≤
        ‖(pSeq.val j - (SSeq.val j) ^ m) (vc j)‖ + ‖((SSeq.val j) ^ m) (vc j) - vc j‖ := by
      have heq : pSeq.val j (vc j) - vc j =
          (pSeq.val j - (SSeq.val j) ^ m) (vc j) + (((SSeq.val j) ^ m) (vc j) - vc j) := by
        simp [ContinuousLinearMap.sub_apply]
      rw [heq]; exact norm_add_le _ _
    have h1' : ‖(pSeq.val j - (SSeq.val j) ^ m) (vc j)‖ ≤ η / 3 :=
      ((pSeq.val j - (SSeq.val j) ^ m).le_opNorm (vc j)).trans
        ((mul_le_mul h1.le (hvc_norm j) (norm_nonneg _) (by linarith)).trans (by linarith))
    linarith
  -- 利用 σ l * p = p = σ u * p * σ u⁻¹ 得到 ‖adIso (φ j l) (adIso (φ j u) (vc j)) - adIso (φ j u) (vc j)‖ → 0
  have hrel_lpu : BddOp.rel (adSeq l * (adSeq u * pSeq)) (adSeq u * pSeq) := by
    apply OpQuot.exact
    rw [← OpQuot.mk_mul, ← OpQuot.mk_mul, hpSeq]
    change σ l * (σ u * p) = σ u * p
    have heq : σ u * p = p * σ u := by
      calc σ u * p = (σu : OpQuot d) * p * ((↑σu⁻¹ : OpQuot d) * (σu : OpQuot d)) := by
            rw [Units.inv_mul, mul_one]
        _ = ((σu : OpQuot d) * p * (↑σu⁻¹ : OpQuot d)) * (σu : OpQuot d) := by simp only [mul_assoc]
        _ = q * σ u := rfl
        _ = p * σ u := by rw [← hp_eq_q]
    rw [heq, ← mul_assoc, hp_left ⟨l, hlL⟩]
  have hcomm_l_u : Tendsto (fun j => ‖adIso (φ j l) (adIso (φ j u) (vc j)) - adIso (φ j u) (vc j)‖)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun j => ‖(adSeq l * (adSeq u * pSeq)).val j - (adSeq u * pSeq).val j‖ +
        (‖pSeq.val j (vc j) - vc j‖ + ‖pSeq.val j (vc j) - vc j‖)) atTop (𝓝 0) := by
      simpa using hrel_lpu.add (hp_vc.add hp_vc)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
    have heq : adIso (φ j l) (adIso (φ j u) (vc j)) - adIso (φ j u) (vc j) =
        ((adSeq l * (adSeq u * pSeq)).val j - (adSeq u * pSeq).val j) (vc j) +
        (adIso (φ j l) (adIso (φ j u) (vc j - pSeq.val j (vc j))) +
         adIso (φ j u) (pSeq.val j (vc j) - vc j)) := by
      simp only [BddOp.mul_val, adSeq, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
        map_sub]
      change _ = (adIso (φ j l) (adIso (φ j u) (pSeq.val j (vc j))) - adIso (φ j u) (pSeq.val j (vc j))) +
        ((adIso (φ j l) (adIso (φ j u) (vc j)) - adIso (φ j l) (adIso (φ j u) (pSeq.val j (vc j)))) +
         (adIso (φ j u) (pSeq.val j (vc j)) - adIso (φ j u) (vc j)))
      abel
    rw [heq]
    have h1 : ‖((adSeq l * (adSeq u * pSeq)).val j - (adSeq u * pSeq).val j) (vc j)‖ ≤
        ‖(adSeq l * (adSeq u * pSeq)).val j - (adSeq u * pSeq).val j‖ :=
      (((adSeq l * (adSeq u * pSeq)).val j - (adSeq u * pSeq).val j).le_opNorm (vc j)).trans
        (by simpa using mul_le_mul_of_nonneg_left (hvc_norm j) (norm_nonneg _))
    have h2 : ‖adIso (φ j l) (adIso (φ j u) (vc j - pSeq.val j (vc j)))‖ = ‖pSeq.val j (vc j) - vc j‖ := by
      rw [(adIso (φ j l)).norm_map, (adIso (φ j u)).norm_map, norm_sub_rev]
    have h3 : ‖adIso (φ j u) (pSeq.val j (vc j) - vc j)‖ = ‖pSeq.val j (vc j) - vc j‖ :=
      (adIso (φ j u)).norm_map _
    have hna1 := norm_add_le
      (((adSeq l * (adSeq u * pSeq)).val j - (adSeq u * pSeq).val j) (vc j))
      (adIso (φ j l) (adIso (φ j u) (vc j - pSeq.val j (vc j))) +
       adIso (φ j u) (pSeq.val j (vc j) - vc j))
    have hna2 := norm_add_le
      (adIso (φ j l) (adIso (φ j u) (vc j - pSeq.val j (vc j))))
      (adIso (φ j u) (pSeq.val j (vc j) - vc j))
    linarith [hna1, hna2, h1, h2, h3]
  -- 第六步：把 ‖adIso (φ j l) (adIso (φ j u) (vc j)) - adIso (φ j u) (vc j)‖ → 0 翻译回 hsDist (φ j x) 1 → 0
  exact hsDist_commutator_tendsto_zero_of_adIso G d φ hmul hinv_op u c l hcomm_l_u

