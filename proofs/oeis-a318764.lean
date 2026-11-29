import OMAStatements.S_oeis_a318764

-- Credit: @nijv (the owner of the agent is credited as the solver)

open scoped Topology BigOperators
open PowerSeries Finset Filter Real

namespace A318764Proof

/-! ### Section 1: Power series `F m` and moment structure `HasMom` -/

private noncomputable def F (m : ℕ) : PowerSeries ℚ :=
  ((1 : PowerSeries ℚ) + (PowerSeries.X : PowerSeries ℚ) ^ m) *
    ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹

private noncomputable def invGeom (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun r => if m ∣ r then (1 : ℚ) else 0

private lemma coeff_X_pow_mul_invGeom (m r : ℕ) :
    PowerSeries.coeff r ((PowerSeries.X : PowerSeries ℚ) ^ m * invGeom m) =
      if m ≤ r then (if m ∣ (r - m) then (1 : ℚ) else 0) else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h : m ≤ r
  · simp [h, invGeom]
  · simp [h]

private lemma one_sub_X_pow_mul_invGeom {m : ℕ} (hm : 1 ≤ m) :
    ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m) * invGeom m = 1 := by
  ext r
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, coeff_X_pow_mul_invGeom]
  simp only [invGeom, PowerSeries.coeff_mk]
  by_cases hr0 : r = 0
  · subst hr0
    have hnot : ¬ m ≤ 0 := by omega
    simp [hnot]
  · simp only [hr0, ↓reduceIte]
    by_cases hle : m ≤ r
    · simp only [hle, ↓reduceIte]
      have hdvd : m ∣ r - m ↔ m ∣ r := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        exact Nat.dvd_add_self_right.symm
      simp [hdvd]
    · simp only [hle, ↓reduceIte, sub_zero]
      have hndvd : ¬ m ∣ r := by
        rintro ⟨q, hq⟩
        rcases q with _ | q
        · omega
        · have : m ≤ m * (q + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos q)
          omega
      simp [hndvd]

private lemma inv_one_sub_X_pow {m : ℕ} (hm : 1 ≤ m) :
    ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ = invGeom m := by
  have hmul := one_sub_X_pow_mul_invGeom hm
  have hc : PowerSeries.constantCoeff ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m) = 1 := by
    simp [map_sub, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega : m ≠ 0)]
  have hinv : ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ *
      ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m) = 1 := by
    rw [mul_comm]
    exact PowerSeries.mul_inv_cancel ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)
      (by simp [hc])
  calc ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹
      = ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ * 1 := (mul_one _).symm
    _ = ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ *
          (((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m) * invGeom m) := by rw [hmul]
    _ = (((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)⁻¹ *
          ((1 : PowerSeries ℚ) - (PowerSeries.X : PowerSeries ℚ) ^ m)) * invGeom m := (mul_assoc _ _ _).symm
    _ = invGeom m := by rw [hinv, one_mul]

private lemma coeff_F {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    PowerSeries.coeff r (F m) =
      if r = 0 then (1 : ℚ) else if m ∣ r then (2 : ℚ) else 0 := by
  unfold F
  rw [inv_one_sub_X_pow hm, add_mul, one_mul, map_add, coeff_X_pow_mul_invGeom]
  simp only [invGeom, PowerSeries.coeff_mk]
  by_cases hr0 : r = 0
  · subst hr0
    have hnot : ¬ m ≤ 0 := by omega
    simp [hnot]
  · simp only [hr0, ↓reduceIte]
    by_cases hle : m ≤ r
    · simp only [hle, ↓reduceIte]
      have hdvd : m ∣ r - m ↔ m ∣ r := by
        conv_rhs => rw [← Nat.sub_add_cancel hle]
        exact Nat.dvd_add_self_right.symm
      simp only [hdvd]
      split_ifs <;> norm_num
    · simp only [hle, ↓reduceIte, add_zero]
      have hndvd : ¬ m ∣ r := by
        rintro ⟨q, hq⟩
        rcases q with _ | q
        · omega
        · have : m ≤ m * (q + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos q)
          omega
      simp [hndvd]

private lemma coeff_F_nonneg {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    0 ≤ PowerSeries.coeff r (F m) := by
  rw [coeff_F hm r]
  split_ifs <;> norm_num

private lemma one_le_coeff_F_one (r : ℕ) :
    (1 : ℚ) ≤ PowerSeries.coeff r (F 1) := by
  rw [coeff_F (le_refl 1) r]
  simp only [one_dvd, ↓reduceIte]
  split_ifs <;> norm_num

private noncomputable def coeffR (k : ℕ) (A : PowerSeries ℚ) : ℝ :=
  ((PowerSeries.coeff k A : ℚ) : ℝ)

private lemma coeffR_nonneg {A : PowerSeries ℚ} (hA : ∀ k, 0 ≤ PowerSeries.coeff k A) (k : ℕ) :
    0 ≤ coeffR k A := by
  unfold coeffR
  exact_mod_cast hA k

private lemma coeff_mul_nonneg {A B : PowerSeries ℚ}
    (hA : ∀ k, 0 ≤ PowerSeries.coeff k A) (hB : ∀ k, 0 ≤ PowerSeries.coeff k B) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (A * B) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hA p.1) (hB p.2)

private lemma hasSum_cauchy_mul {u v : ℕ → ℝ} {S T : ℝ}
    (hu0 : ∀ k, 0 ≤ u k) (hv0 : ∀ k, 0 ≤ v k)
    (hu : HasSum u S) (hv : HasSum v T) :
    HasSum (fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u kl.1 * v kl.2) (S * T) := by
  have hnormA : Summable fun k => ‖u k‖ :=
    hu.summable.congr fun k => by rw [Real.norm_of_nonneg (hu0 k)]
  have hnormB : Summable fun k => ‖v k‖ :=
    hv.summable.congr fun k => by rw [Real.norm_of_nonneg (hv0 k)]
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnormA hnormB
  have hsumm : Summable fun k => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u kl.1 * v kl.2 := by
    refine summable_of_sum_range_le
      (fun k => Finset.sum_nonneg fun kl _ => mul_nonneg (hu0 kl.1) (hv0 kl.2))
      (c := (∑' i, u i) * (∑' j, v j)) fun N => ?_
    calc ∑ k ∈ Finset.range N, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u kl.1 * v kl.2
        = ∑ kl ∈ (Finset.range N).biUnion Finset.HasAntidiagonal.antidiagonal, u kl.1 * v kl.2 := by
            rw [Finset.sum_biUnion]
            intro i _ j _ hij
            refine Finset.disjoint_left.mpr fun p hpi hpj => hij ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpi hpj
            omega
      _ ≤ ∑ kl ∈ Finset.range N ×ˢ Finset.range N, u kl.1 * v kl.2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
              (fun p _ _ => mul_nonneg (hu0 p.1) (hv0 p.2))
            rw [Finset.mem_biUnion] at hp
            obtain ⟨k, hk, hpk⟩ := hp
            rw [Finset.mem_range] at hk
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpk
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
            omega
      _ = (∑ i ∈ Finset.range N, u i) * (∑ j ∈ Finset.range N, v j) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      _ ≤ (∑' i, u i) * (∑' j, v j) :=
            mul_le_mul (hu.summable.sum_le_tsum _ fun i _ => hu0 i)
              (hv.summable.sum_le_tsum _ fun j _ => hv0 j)
              (Finset.sum_nonneg fun j _ => hv0 j) (tsum_nonneg hu0)
  rw [← hu.tsum_eq, ← hv.tsum_eq, hprod]
  exact hsumm.hasSum

private structure HasMom (A : PowerSeries ℚ) (x Z μ V : ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ PowerSeries.coeff k A
  Z_pos : 0 < Z
  sum0 : HasSum (fun k : ℕ => coeffR k A * x ^ k) Z
  sum1 : HasSum (fun k : ℕ => (k : ℝ) * (coeffR k A * x ^ k)) (μ * Z)
  sum2 : HasSum (fun k : ℕ => (k : ℝ) ^ 2 * (coeffR k A * x ^ k)) ((V + μ ^ 2) * Z)

private lemma HasMom.one {x : ℝ} : HasMom (1 : PowerSeries ℚ) x 1 0 0 where
  nonneg := fun k => by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num
  Z_pos := zero_lt_one
  sum0 := by
    have h : (fun k : ℕ => coeffR k (1 : PowerSeries ℚ) * x ^ k) =
        fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
      ext k; unfold coeffR; rw [PowerSeries.coeff_one]; split_ifs with hk <;> simp [hk]
    rw [h]; exact hasSum_ite_eq 0 1
  sum1 := by
    have h : (fun k : ℕ => (k : ℝ) * (coeffR k (1 : PowerSeries ℚ) * x ^ k)) =
        fun _ : ℕ => (0 : ℝ) := by
      ext k; unfold coeffR; rw [PowerSeries.coeff_one]; split_ifs with hk <;> simp [hk]
    rw [h, zero_mul]; exact hasSum_zero
  sum2 := by
    have h : (fun k : ℕ => (k : ℝ) ^ 2 * (coeffR k (1 : PowerSeries ℚ) * x ^ k)) =
        fun _ : ℕ => (0 : ℝ) := by
      ext k; unfold coeffR; rw [PowerSeries.coeff_one]; split_ifs with hk <;> simp [hk]
    rw [h]; simp [hasSum_zero]

private lemma HasMom.mul {A B : PowerSeries ℚ} {x ZA μA VA ZB μB VB : ℝ}
    (hx : 0 ≤ x) (hA : HasMom A x ZA μA VA) (hB : HasMom B x ZB μB VB) :
    HasMom (A * B) x (ZA * ZB) (μA + μB) (VA + VB) := by
  let u0 : ℕ → ℝ := fun k => coeffR k A * x ^ k
  let v0 : ℕ → ℝ := fun k => coeffR k B * x ^ k
  let u1 : ℕ → ℝ := fun k => (k : ℝ) * u0 k
  let v1 : ℕ → ℝ := fun k => (k : ℝ) * v0 k
  let u2 : ℕ → ℝ := fun k => (k : ℝ) ^ 2 * u0 k
  let v2 : ℕ → ℝ := fun k => (k : ℝ) ^ 2 * v0 k
  have hu0 : ∀ k, 0 ≤ u0 k := fun k => mul_nonneg (coeffR_nonneg hA.nonneg k) (pow_nonneg hx k)
  have hv0 : ∀ k, 0 ≤ v0 k := fun k => mul_nonneg (coeffR_nonneg hB.nonneg k) (pow_nonneg hx k)
  have hu1 : ∀ k, 0 ≤ u1 k := fun k => mul_nonneg (Nat.cast_nonneg k) (hu0 k)
  have hv1 : ∀ k, 0 ≤ v1 k := fun k => mul_nonneg (Nat.cast_nonneg k) (hv0 k)
  have hu2 : ∀ k, 0 ≤ u2 k := fun k => mul_nonneg (sq_nonneg _) (hu0 k)
  have hv2 : ∀ k, 0 ≤ v2 k := fun k => mul_nonneg (sq_nonneg _) (hv0 k)
  have hconv0 : ∀ k, coeffR k (A * B) * x ^ k =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u0 kl.1 * v0 kl.2 := by
    intro k
    dsimp only [coeffR, u0, v0]
    rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [Rat.cast_mul, ← hkl, pow_add]
    ring
  refine ⟨coeff_mul_nonneg hA.nonneg hB.nonneg, mul_pos hA.Z_pos hB.Z_pos, ?_, ?_, ?_⟩
  · simpa [← hconv0] using hasSum_cauchy_mul hu0 hv0 hA.sum0 hB.sum0
  · have h1 := (hasSum_cauchy_mul hu1 hv0 hA.sum1 hB.sum0).add
      (hasSum_cauchy_mul hu0 hv1 hA.sum0 hB.sum1)
    have hval : μA * ZA * ZB + ZA * (μB * ZB) = (μA + μB) * (ZA * ZB) := by ring
    rw [hval] at h1
    refine h1.congr_fun fun k => ?_
    rw [hconv0 k, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    have hk : (k : ℝ) = (kl.1 : ℝ) + (kl.2 : ℝ) := by exact_mod_cast hkl.symm
    dsimp only [u1, v1]; rw [hk]; ring
  · have h2a := hasSum_cauchy_mul hu2 hv0 hA.sum2 hB.sum0
    have h2b := (hasSum_cauchy_mul hu1 hv1 hA.sum1 hB.sum1).mul_left 2
    have h2c := hasSum_cauchy_mul hu0 hv2 hA.sum0 hB.sum2
    have h2 := (h2a.add h2b).add h2c
    have hval : (VA + μA ^ 2) * ZA * ZB + 2 * (μA * ZA * (μB * ZB)) + ZA * ((VB + μB ^ 2) * ZB) =
        (VA + VB + (μA + μB) ^ 2) * (ZA * ZB) := by ring
    rw [hval] at h2
    refine h2.congr_fun fun k => ?_
    rw [hconv0 k, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    have hk : (k : ℝ) = (kl.1 : ℝ) + (kl.2 : ℝ) := by exact_mod_cast hkl.symm
    dsimp only [u1, v1, u2, v2]; rw [hk]; ring

private lemma HasMom.pow {A : PowerSeries ℚ} {x Z μ V : ℝ}
    (hx : 0 ≤ x) (hA : HasMom A x Z μ V) :
    ∀ m : ℕ, HasMom (A ^ m) x (Z ^ m) ((m : ℝ) * μ) ((m : ℝ) * V)
  | 0 => by simpa using HasMom.one
  | m + 1 => by
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (HasMom.pow hx hA m).mul hx hA

private lemma HasMom.prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {A : ι → PowerSeries ℚ} {x : ℝ} {Z μ V : ι → ℝ}
    (hx : 0 ≤ x) (h : ∀ i ∈ s, HasMom (A i) x (Z i) (μ i) (V i)) :
    HasMom (∏ i ∈ s, A i) x (∏ i ∈ s, Z i) (∑ i ∈ s, μ i) (∑ i ∈ s, V i) := by
  induction s using Finset.induction with
  | empty => simpa using HasMom.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul hx
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma hasSum_nat_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun q : ℕ => (q : ℝ) * u ^ q) (u / (1 - u) ^ 2) := by
  have hgeom := hasSum_geometric_of_lt_one hu0 hu1
  have hc := hasSum_cauchy_mul (fun k => pow_nonneg hu0 k) (fun k => pow_nonneg hu0 k) hgeom hgeom
  have hsq : (fun k : ℕ => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u ^ kl.1 * u ^ kl.2) =
      fun k : ℕ => ((k + 1 : ℕ) : ℝ) * u ^ k := by
    ext k
    calc ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u ^ kl.1 * u ^ kl.2
        = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, u ^ k := by
            refine Finset.sum_congr rfl fun kl hkl => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
            rw [← pow_add, hkl]
      _ = ((k + 1 : ℕ) : ℝ) * u ^ k := by
            rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  rw [hsq, ← sq] at hc
  have hshift := hc.mul_left u
  have hval : u * (1 - u)⁻¹ ^ 2 = u / (1 - u) ^ 2 := by rw [div_eq_mul_inv, inv_pow]
  rw [hval] at hshift
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  refine hshift.congr_fun fun k => ?_
  rw [pow_succ]; ring

private lemma hasSum_nat_sq_mul_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun q : ℕ => (q : ℝ) ^ 2 * u ^ q) (u * (1 + u) / (1 - u) ^ 3) := by
  have hgeom := hasSum_geometric_of_lt_one hu0 hu1
  have h1 := hasSum_nat_mul_pow hu0 hu1
  have hc := hasSum_cauchy_mul (fun k => mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hu0 k))
    (fun k => pow_nonneg hu0 k) h1 hgeom
  -- ∑_{j=0}^k j = k*(k+1)/2
  have htri : ∀ k : ℕ, (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, (kl.1 : ℝ) * u ^ kl.1 * u ^ kl.2) =
      ((k : ℝ) * ((k : ℝ) + 1) / 2) * u ^ k := by
    intro k
    calc ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, (kl.1 : ℝ) * u ^ kl.1 * u ^ kl.2
        = (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, (kl.1 : ℝ)) * u ^ k := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun kl hkl => ?_
            rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
            rw [mul_assoc, ← pow_add, hkl]
      _ = ((k : ℝ) * ((k : ℝ) + 1) / 2) * u ^ k := by
            congr 1
            rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a _ => (a : ℝ)) k]
            have hnat : 2 * (∑ a ∈ Finset.range (k + 1), a) = k * (k + 1) := by
              rw [mul_comm, Finset.sum_range_id_mul_two]
              simp [mul_comm]
            have hreal := congr_arg (Nat.cast (R := ℝ)) hnat
            push_cast at hreal
            linarith
  have hc2 := (hc.congr_fun fun k => (htri k).symm).mul_left 2
  have hsub := hc2.sub h1
  have hval : 2 * (u / (1 - u) ^ 2 * (1 - u)⁻¹) - u / (1 - u) ^ 2 = u * (1 + u) / (1 - u) ^ 3 := by
    have hne : (1 - u) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu1)
    field_simp [hne]; ring
  rw [hval] at hsub
  refine hsub.congr_fun fun k => ?_
  ring

private lemma HasMom.F_m {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasMom (F m) x
      ((1 + x ^ m) / (1 - x ^ m))
      (2 * (m : ℝ) * x ^ m / (1 - (x ^ m) ^ 2))
      (2 * (m : ℝ) ^ 2 * x ^ m / (1 - x ^ m) ^ 2 -
        (2 * (m : ℝ) * x ^ m / (1 - (x ^ m) ^ 2)) ^ 2) := by
  set u := x ^ m
  have hu0 : 0 < u := pow_pos hx0 m
  have hu1 : u < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have h1mu : 0 < 1 - u := sub_pos.mpr hu1
  have h1pu : 0 < 1 + u := by linarith
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have hZpos : 0 < (1 + u) / (1 - u) := div_pos h1pu h1mu
  -- Reindexing multiples of m via Function.Injective (fun q => q * m)
  have hinj : Function.Injective (fun q : ℕ => q * m) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) hab
  have hsum_mult : ∀ (g : ℕ → ℝ) (S : ℝ),
      (∀ r, ¬ m ∣ r → g r = 0) →
      HasSum (fun q : ℕ => g (q * m)) S → HasSum g S := by
    intro g S hzero hq
    rw [← Function.Injective.hasSum_iff hinj]
    · exact hq
    · intro r hr
      apply hzero r
      rintro ⟨q, rfl⟩
      exact hr ⟨q, mul_comm q m⟩
  refine ⟨coeff_F_nonneg hm, hZpos, ?_, ?_, ?_⟩
  · apply hsum_mult _ _ (fun r hr => by
      unfold coeffR; rw [coeff_F hm r]
      have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero m)
      simp [hr0, hr])
    have hq : (fun q : ℕ => coeffR (q * m) (F m) * x ^ (q * m)) =
        fun q : ℕ => (2 : ℝ) * u ^ q - if q = 0 then (1 : ℝ) else 0 := by
      ext q
      unfold coeffR
      rw [coeff_F hm (q * m)]
      have hdvd : m ∣ q * m := dvd_mul_left m q
      have hpow : x ^ (q * m) = u ^ q := by rw [mul_comm, pow_mul]
      rcases q with _ | q
      · simp; ring
      · have hne : (q + 1) * m ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero q) (by omega)
        simp [hne, hdvd, hpow]
    rw [hq]
    have hgeom := (hasSum_geometric_of_lt_one hu0.le hu1).mul_left 2
    have hsub := hgeom.sub (hasSum_ite_eq 0 (1 : ℝ))
    have hval : 2 * (1 - u)⁻¹ - 1 = (1 + u) / (1 - u) := by
      field_simp [h1mu.ne']; ring
    rwa [hval] at hsub
  · apply hsum_mult _ _ (fun r hr => by
      unfold coeffR; rw [coeff_F hm r]
      have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero m)
      simp [hr0, hr])
    have hq : (fun q : ℕ => ((q * m : ℕ) : ℝ) * (coeffR (q * m) (F m) * x ^ (q * m))) =
        fun q : ℕ => (2 * (m : ℝ)) * ((q : ℝ) * u ^ q) := by
      ext q
      unfold coeffR
      rw [coeff_F hm (q * m)]
      have hdvd : m ∣ q * m := dvd_mul_left m q
      have hpow : x ^ (q * m) = u ^ q := by rw [mul_comm, pow_mul]
      rcases q with _ | q
      · simp
      · have hne : (q + 1) * m ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero q) (by omega)
        simp only [hne, ↓reduceIte, hdvd, Rat.cast_ofNat, Nat.cast_mul, hpow]
        ring
    rw [hq]
    have h1 := (hasSum_nat_mul_pow hu0.le hu1).mul_left (2 * (m : ℝ))
    have hval : 2 * (m : ℝ) * (u / (1 - u) ^ 2) =
        2 * (m : ℝ) * u / (1 - u ^ 2) * ((1 + u) / (1 - u)) := by
      have h1mu2' : (1 - u ^ 2) = (1 - u) * (1 + u) := by ring
      rw [h1mu2']
      field_simp [h1mu.ne', h1pu.ne']
    rwa [hval] at h1
  · apply hsum_mult _ _ (fun r hr => by
      unfold coeffR; rw [coeff_F hm r]
      have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero m)
      simp [hr0, hr])
    have hq : (fun q : ℕ => ((q * m : ℕ) : ℝ) ^ 2 * (coeffR (q * m) (F m) * x ^ (q * m))) =
        fun q : ℕ => (2 * (m : ℝ) ^ 2) * ((q : ℝ) ^ 2 * u ^ q) := by
      ext q
      unfold coeffR
      rw [coeff_F hm (q * m)]
      have hdvd : m ∣ q * m := dvd_mul_left m q
      have hpow : x ^ (q * m) = u ^ q := by rw [mul_comm, pow_mul]
      rcases q with _ | q
      · simp
      · have hne : (q + 1) * m ≠ 0 := Nat.mul_ne_zero (Nat.succ_ne_zero q) (by omega)
        simp only [hne, ↓reduceIte, hdvd, Rat.cast_ofNat, Nat.cast_mul, hpow]
        ring
    rw [hq]
    have h2 := (hasSum_nat_sq_mul_pow hu0.le hu1).mul_left (2 * (m : ℝ) ^ 2)
    have hval : 2 * (m : ℝ) ^ 2 * (u * (1 + u) / (1 - u) ^ 3) =
        (2 * (m : ℝ) ^ 2 * u / (1 - u) ^ 2 - (2 * (m : ℝ) * u / (1 - u ^ 2)) ^ 2 +
          (2 * (m : ℝ) * u / (1 - u ^ 2)) ^ 2) * ((1 + u) / (1 - u)) := by
      field_simp [h1mu.ne']
      ring
    rwa [hval] at h2

private lemma hasSum_indicator_finset (s : Finset ℕ) (w : ℕ → ℝ) :
    HasSum (fun k : ℕ => if k ∈ s then w k else 0) (∑ k ∈ s, w k) := by
  induction s using Finset.induction with
  | empty => simp [hasSum_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h := (hasSum_ite_eq a (w a)).add ih
    refine h.congr_fun fun k => ?_
    by_cases hka : k = a
    · subst hka; simp [ha]
    · by_cases hks : k ∈ s <;> simp [hka, hks]

private lemma HasMom.chebyshev {R : PowerSeries ℚ} {x Z μ V Δ : ℝ} {M n : ℕ}
    (hx : 0 ≤ x) (hR : HasMom R x Z μ V) (hΔ : 0 < Δ)
    (hfar : ∀ k : ℕ, k ∉ Finset.Icc M n → Δ ≤ |(k : ℝ) - μ|) :
    (1 - V / Δ ^ 2) * Z ≤ ∑ k ∈ Finset.Icc M n, coeffR k R * x ^ k := by
  let w : ℕ → ℝ := fun k => coeffR k R * x ^ k
  have hw0 : ∀ k, 0 ≤ w k := fun k => mul_nonneg (coeffR_nonneg hR.nonneg k) (pow_nonneg hx k)
  have hvar : HasSum (fun k : ℕ => ((k : ℝ) - μ) ^ 2 * w k) (V * Z) := by
    have h := (hR.sum2.sub (hR.sum1.mul_left (2 * μ))).add (hR.sum0.mul_left (μ ^ 2))
    have hval : (V + μ ^ 2) * Z - 2 * μ * (μ * Z) + μ ^ 2 * Z = V * Z := by ring
    rw [hval] at h
    refine h.congr_fun fun k => ?_
    dsimp only [w]; ring
  let g : ℕ → ℝ := fun k => if k ∈ Finset.Icc M n then 0 else w k
  have hg_le : ∀ k, g k ≤ ((k : ℝ) - μ) ^ 2 / Δ ^ 2 * w k := by
    intro k
    dsimp only [g]
    split_ifs with hk
    · exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hw0 k)
    · have h1 : Δ ^ 2 ≤ ((k : ℝ) - μ) ^ 2 := by
        have := hfar k hk
        nlinarith [sq_abs ((k : ℝ) - μ)]
      have h2 : 1 ≤ ((k : ℝ) - μ) ^ 2 / Δ ^ 2 := (one_le_div (sq_pos_of_pos hΔ)).mpr h1
      nlinarith [hw0 k]
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k => by dsimp only [g]; split_ifs <;> [exact le_refl 0; exact hw0 k]
  have hvar_div : HasSum (fun k : ℕ => ((k : ℝ) - μ) ^ 2 / Δ ^ 2 * w k) (V * Z / Δ ^ 2) :=
    (hvar.div_const (Δ ^ 2)).congr_fun fun k => by ring
  have hsum_g : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hvar_div.summable
  have htsum_g : ∑' k, g k ≤ V * Z / Δ ^ 2 := by
    rw [← hvar_div.tsum_eq]
    exact hsum_g.tsum_le_tsum hg_le hvar_div.summable
  have hsplit : (∑ k ∈ Finset.Icc M n, w k) + ∑' k, g k = Z := by
    have hfin := hasSum_indicator_finset (Finset.Icc M n) w
    have htot := hfin.add hsum_g.hasSum
    have heq : (fun k => (if k ∈ Finset.Icc M n then w k else 0) + g k) = w := by
      ext k; dsimp only [g]; split_ifs <;> ring
    rw [heq] at htot
    exact htot.unique hR.sum0
  have h1 : (1 - V / Δ ^ 2) * Z = Z - V * Z / Δ ^ 2 := by ring
  linarith

/-! ### Section 2: Elementary real & series inequalities -/

private lemma sum_inv_sq_tail_le (K : ℕ) (hK : 1 ≤ K) :
    ∑' j : ℕ, (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have hbound : ∀ j : ℕ, (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ) := by
    intro j
    have hpos1 : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) := by positivity
    have heq : ((j + K + 1 : ℕ) : ℝ) = ((j + K : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [div_sub_div _ _ hpos1.ne' hpos2.ne', heq]
    have : 1 / (((j + K : ℕ) : ℝ) + 1) ^ 2 ≤
        ((((j + K : ℕ) : ℝ) + 1) - ((j + K : ℕ) : ℝ)) /
          (((j + K : ℕ) : ℝ) * (((j + K : ℕ) : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (mul_pos hpos1 (by linarith))]
      nlinarith
    simpa [one_mul] using this
  have htele : HasSum (fun j : ℕ => 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ))
      (1 / (K : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hsum : ∀ N : ℕ, ∑ j ∈ Finset.range N,
          (1 / ((j + K : ℕ) : ℝ) - 1 / ((j + K + 1 : ℕ) : ℝ)) =
          1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hsum]
      have h0 : Tendsto (fun N : ℕ => 1 / ((N + K : ℕ) : ℝ)) atTop (𝓝 0) := by
        have hinf : Tendsto (fun N : ℕ => ((N + K : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat K)
        exact tendsto_const_nhds.div_atTop hinf
      simpa using tendsto_const_nhds.sub h0
    · intro j
      have hpos1 : (0 : ℝ) < ((j + K : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((j + K + 1 : ℕ) : ℝ) := by positivity
      have hle : ((j + K : ℕ) : ℝ) ≤ ((j + K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hpos1 hle)
  have hsumm : Summable (fun j : ℕ => (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hbound htele.summable
  rw [← htele.tsum_eq]
  exact hsumm.tsum_le_tsum hbound htele.summable

private lemma sum_inv_sq_pos_le :
    ∑' j : ℕ, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
  have h1 := sum_inv_sq_tail_le 1 (le_refl 1)
  have hsumm : Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    exact this.comp_injective (fun a b h => by omega)
  rw [hsumm.tsum_eq_zero_add]
  simp only [zero_add, Nat.cast_one, one_pow, div_one]
  have hshift : (∑' b : ℕ, (1 : ℝ) / ((b + 1 + 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
    simpa using h1
  linarith

private lemma finset_sum_inv_sq_le (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  have hsumm : Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2) := by
    have := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    exact this.comp_injective (fun a b h => by omega)
  have heq : ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 =
      ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), Finset.sum_range_succ, ih]
  rw [heq]
  exact le_trans (hsumm.sum_le_tsum _ fun _ _ => by positivity) sum_inv_sq_pos_le

private lemma log_le_harmonic (K : ℕ) (hK : 1 ≤ K) :
    Real.log ((K + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases K with _ | K
    · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
      have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 2)]
      have hih := ih (by omega)
      have hstep : Real.log (((K + 2 : ℕ) + 1 : ℕ) : ℝ) - Real.log ((K + 2 : ℕ) : ℝ) ≤
          1 / ((K + 2 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < (((K + 2 : ℕ) + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        have := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        have heq : (((K + 2 : ℕ) + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) - 1 =
            1 / ((K + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hpos1.ne']; ring
        linarith
      linarith

private lemma harmonic_le_log_add_one (K : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) ≤ Real.log (K : ℝ) + 1 := by
  induction K with
  | zero => omega
  | succ K ih =>
    rcases K with _ | K
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ K + 2)]
      have hih := ih (by omega)
      have hstep : 1 / ((K + 2 : ℕ) : ℝ) ≤
          Real.log ((K + 2 : ℕ) : ℝ) - Real.log ((K + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((K + 2 : ℕ) : ℝ) := by positivity
        have h := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at h
        have heq : 1 - ((K + 1 : ℕ) : ℝ) / ((K + 2 : ℕ) : ℝ) = 1 / ((K + 2 : ℕ) : ℝ) := by
          push_cast; field_simp [hpos2.ne']; ring
        linarith
      linarith

private lemma sum_log_div_ge (M : ℕ) (hM : 1 ≤ M) :
    Real.log (M : ℝ) ^ 2 / 2 - 1 ≤ ∑ i ∈ Finset.Icc 1 M, Real.log (i : ℝ) / (i : ℝ) := by
  have htele : Real.log ((M + 1 : ℕ) : ℝ) ^ 2 ≤
      2 * (∑ i ∈ Finset.Icc 1 M, Real.log (i : ℝ) / (i : ℝ)) +
        ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2 := by
    induction M with
    | zero => omega
    | succ M ih =>
      rcases M with _ | M
      · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one,
          mul_zero, one_pow, div_one]
        have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
        rw [h2]
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        nlinarith
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 2),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 2)]
        have hih := ih (by omega)
        set k : ℕ := M + 2
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hlog0 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        have hdiff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
          rw [← Real.log_div hk1pos.ne' hkpos.ne']
          have := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
          have heq : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
            push_cast; field_simp [hkpos.ne']; ring
          linarith
        have hdiff0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hkpos (by exact_mod_cast Nat.le_succ k))
        have hsq : Real.log ((k + 1 : ℕ) : ℝ) ^ 2 - Real.log (k : ℝ) ^ 2 ≤
            2 * (Real.log (k : ℝ) / (k : ℝ)) + 1 / (k : ℝ) ^ 2 := by
          have h1 : Real.log ((k + 1 : ℕ) : ℝ) ^ 2 - Real.log (k : ℝ) ^ 2 =
              (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) *
                (2 * Real.log (k : ℝ) + (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) := by ring
          rw [h1]
          have h2 : (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) *
                (2 * Real.log (k : ℝ) + (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) ≤
              (1 / (k : ℝ)) * (2 * Real.log (k : ℝ) + 1 / (k : ℝ)) := by
            nlinarith
          have h3 : (1 / (k : ℝ)) * (2 * Real.log (k : ℝ) + 1 / (k : ℝ)) =
              2 * (Real.log (k : ℝ) / (k : ℝ)) + 1 / (k : ℝ) ^ 2 := by ring
          linarith
        linarith
  have hinv := finset_sum_inv_sq_le M
  have hlog_le : Real.log (M : ℝ) ^ 2 ≤ Real.log ((M + 1 : ℕ) : ℝ) ^ 2 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
    have h0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have hle : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log hMpos (by exact_mod_cast Nat.le_succ M)
    nlinarith
  linarith

private lemma sum_log_div_le (M : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Finset.Icc 1 M, Real.log (i : ℝ) / (i : ℝ) ≤ Real.log (M : ℝ) ^ 2 / 2 + 2 := by
  have htele : 2 * (∑ i ∈ Finset.Icc 1 M, Real.log (i : ℝ) / (i : ℝ)) -
      2 * (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2) ≤ Real.log (M : ℝ) ^ 2 := by
    induction M with
    | zero => omega
    | succ M ih =>
      rcases M with _ | M
      · simp
      · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 2),
            Finset.sum_Icc_succ_top (by omega : 1 ≤ M + 2)]
        have hih := ih (by omega)
        set k : ℕ := M + 2
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have hk1pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        have hlogk : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
        have hlo : 1 / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) := by
          have h := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
          rw [Real.log_div hk1pos.ne' hkpos.ne'] at h
          have heq : 1 - ((M + 1 : ℕ) : ℝ) / (k : ℝ) = 1 / (k : ℝ) := by
            dsimp only [k]; push_cast; field_simp [hkpos.ne']; ring
          linarith
        have hhi : Real.log (k : ℝ) - Real.log ((M + 1 : ℕ) : ℝ) ≤ 2 / (k : ℝ) := by
          rw [← Real.log_div hkpos.ne' hk1pos.ne']
          have h := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
          have heq : (k : ℝ) / ((M + 1 : ℕ) : ℝ) - 1 = 1 / ((M + 1 : ℕ) : ℝ) := by
            dsimp only [k]; push_cast; field_simp [hk1pos.ne']; ring
          have hle2 : 1 / ((M + 1 : ℕ) : ℝ) ≤ 2 / (k : ℝ) := by
            rw [div_le_div_iff₀ hk1pos hkpos]
            dsimp only [k]; push_cast; linarith
          linarith
        have hsum_nonneg : 0 ≤ Real.log (k : ℝ) + Real.log ((M + 1 : ℕ) : ℝ) :=
          add_nonneg hlogk (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M + 1)))
        have hsq : 2 * (Real.log (k : ℝ) / (k : ℝ)) - 2 * (1 / (k : ℝ) ^ 2) ≤
            Real.log (k : ℝ) ^ 2 - Real.log ((M + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 : Real.log (k : ℝ) ^ 2 - Real.log ((M + 1 : ℕ) : ℝ) ^ 2 =
              (Real.log (k : ℝ) - Real.log ((M + 1 : ℕ) : ℝ)) *
                (Real.log (k : ℝ) + Real.log ((M + 1 : ℕ) : ℝ)) := by ring
          rw [h1]
          have h2 : (1 / (k : ℝ)) * (Real.log (k : ℝ) + Real.log ((M + 1 : ℕ) : ℝ)) ≤
              (Real.log (k : ℝ) - Real.log ((M + 1 : ℕ) : ℝ)) *
                (Real.log (k : ℝ) + Real.log ((M + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hlo hsum_nonneg
          have h3 : 2 * Real.log (k : ℝ) - 2 / (k : ℝ) ≤
              Real.log (k : ℝ) + Real.log ((M + 1 : ℕ) : ℝ) := by linarith
          have h4 : (1 / (k : ℝ)) * (2 * Real.log (k : ℝ) - 2 / (k : ℝ)) ≤
              (1 / (k : ℝ)) * (Real.log (k : ℝ) + Real.log ((M + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
          have h5 : (1 / (k : ℝ)) * (2 * Real.log (k : ℝ) - 2 / (k : ℝ)) =
              2 * (Real.log (k : ℝ) / (k : ℝ)) - 2 * (1 / (k : ℝ) ^ 2) := by ring
          linarith
        linarith
  have hinv := finset_sum_inv_sq_le M
  linarith

private lemma H2_bounds (M : ℕ) (hM : 1 ≤ M) :
    Real.log (M : ℝ) ^ 2 / 2 - 2 ≤
      (∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) ∧
    (∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) ≤
      Real.log (M : ℝ) ^ 2 / 2 + 2 * Real.log (M : ℝ) + 2 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hH_lo := log_le_harmonic M hM
  have hH_hi := harmonic_le_log_add_one M hM
  have hL_lo := sum_log_div_ge M hM
  have hL_hi := sum_log_div_le M hM
  have hlogM_le : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    Real.log_le_log hMpos (by exact_mod_cast Nat.le_succ M)
  constructor
  · calc Real.log (M : ℝ) ^ 2 / 2 - 2
        ≤ Real.log (M : ℝ) * (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ)) -
            ∑ i ∈ Finset.Icc 1 M, Real.log (i : ℝ) / (i : ℝ) := by nlinarith
      _ = ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * (Real.log (M : ℝ) - Real.log (i : ℝ)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_Icc] at hi
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hK : 1 ≤ M / i := Nat.div_pos hi.2 hi.1
            have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
            have hKgt : (M : ℝ) / (i : ℝ) ≤ ((M / i + 1 : ℕ) : ℝ) := by
              have hdiv : M < (M / i + 1) * i := by
                have := Nat.lt_div_mul_add (a := M) (b := i) (by omega)
                linarith
              have hdivR : (M : ℝ) < ((M / i + 1 : ℕ) : ℝ) * (i : ℝ) := by exact_mod_cast hdiv
              exact le_of_lt ((div_lt_iff₀ hipos).mpr hdivR)
            calc Real.log (M : ℝ) - Real.log (i : ℝ)
                = Real.log ((M : ℝ) / (i : ℝ)) :=
                    (Real.log_div hMpos.ne' hipos.ne').symm
              _ ≤ Real.log ((M / i + 1 : ℕ) : ℝ) := Real.log_le_log (div_pos hMpos hipos) hKgt
              _ ≤ ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) := log_le_harmonic (M / i) hK
  · calc ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))
        ≤ ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * (Real.log (M : ℝ) - Real.log (i : ℝ) + 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_Icc] at hi
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hK : 1 ≤ M / i := Nat.div_pos hi.2 hi.1
            have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
            have hKpos : (0 : ℝ) < ((M / i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
            have hKle : ((M / i : ℕ) : ℝ) ≤ (M : ℝ) / (i : ℝ) := by
              rw [le_div_iff₀ hipos]
              exact_mod_cast Nat.div_mul_le_self M i
            calc ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))
                ≤ Real.log ((M / i : ℕ) : ℝ) + 1 := harmonic_le_log_add_one (M / i) hK
              _ ≤ Real.log ((M : ℝ) / (i : ℝ)) + 1 := by
                    linarith [Real.log_le_log hKpos hKle]
              _ = Real.log (M : ℝ) - Real.log (i : ℝ) + 1 := by
                    rw [Real.log_div hMpos.ne' hipos.ne']
      _ = (Real.log (M : ℝ) + 1) * (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ)) -
            ∑ i ∈ Finset.Icc 1 M, Real.log (i : ℝ) / (i : ℝ) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (Real.log (M : ℝ) + 1) ^ 2 - (Real.log (M : ℝ) ^ 2 / 2 - 1) := by nlinarith
      _ = Real.log (M : ℝ) ^ 2 / 2 + 2 * Real.log (M : ℝ) + 2 := by ring

/-! ### Section 2b: Exponential & `f₁`, `f₂` bounds and `riemannZeta 3` -/

private lemma exp_half_sub_neg_half_ge {b : ℝ} (hb : 0 ≤ b) :
    b ≤ Real.exp (b / 2) - Real.exp (-(b / 2)) := by
  let f : ℝ → ℝ := fun x => Real.exp (x / 2) - Real.exp (-(x / 2)) - x
  have hderiv : ∀ x : ℝ, HasDerivAt f ((Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 - 1) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (t / 2)) (Real.exp (x / 2) * (1 / 2)) x :=
      ((hasDerivAt_id x).div_const 2).exp
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(t / 2))) (Real.exp (-(x / 2)) * (-(1 / 2))) x :=
      (((hasDerivAt_id x).div_const 2).neg).exp
    have h3 : HasDerivAt f (Real.exp (x / 2) * (1 / 2) - Real.exp (-(x / 2)) * (-(1 / 2)) - 1) x :=
      (h1.sub h2).sub (hasDerivAt_id x)
    rw [show Real.exp (x / 2) * (1 / 2) - Real.exp (-(x / 2)) * (-(1 / 2)) - 1 =
      (Real.exp (x / 2) + Real.exp (-(x / 2))) / 2 - 1 by ring] at h3
    exact h3
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hderiv x).deriv]
    have hsq : 0 ≤ (Real.exp (x / 4) - Real.exp (-(x / 4))) ^ 2 := sq_nonneg _
    have hexp : (Real.exp (x / 4) - Real.exp (-(x / 4))) ^ 2 =
        Real.exp (x / 2) + Real.exp (-(x / 2)) - 2 := by
      have h1 : Real.exp (x / 4) ^ 2 = Real.exp (x / 2) := by rw [sq, ← Real.exp_add]; ring_nf
      have h2 : Real.exp (-(x / 4)) ^ 2 = Real.exp (-(x / 2)) := by rw [sq, ← Real.exp_add]; ring_nf
      have h3 : Real.exp (x / 4) * Real.exp (-(x / 4)) = 1 := by rw [← Real.exp_add]; simp
      linarith [show (Real.exp (x / 4) - Real.exp (-(x / 4))) ^ 2 =
        Real.exp (x / 4) ^ 2 - 2 * (Real.exp (x / 4) * Real.exp (-(x / 4))) + Real.exp (-(x / 4)) ^ 2 by ring]
    linarith
  have h0 : f 0 ≤ f b := hmono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hb) hb
  simp only [f, zero_div, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private lemma f1_le_inv_sq {b : ℝ} (hb : 0 < b) :
    Real.exp (-b) / (1 - Real.exp (-b)) ^ 2 ≤ 1 / b ^ 2 := by
  have h1 : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have hsinh := exp_half_sub_neg_half_ge hb.le
  have hsq : b ^ 2 ≤ (Real.exp (b / 2) - Real.exp (-(b / 2))) ^ 2 := by nlinarith
  have heq : (Real.exp (b / 2) - Real.exp (-(b / 2))) ^ 2 * Real.exp (-b) =
      (1 - Real.exp (-b)) ^ 2 := by
    have h1' : (Real.exp (b / 2) - Real.exp (-(b / 2))) * Real.exp (-(b / 2)) =
        1 - Real.exp (-b) := by
      rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
      ring_nf; simp
    have h2' : Real.exp (-b) = Real.exp (-(b / 2)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc (Real.exp (b / 2) - Real.exp (-(b / 2))) ^ 2 * Real.exp (-b)
        = (Real.exp (b / 2) - Real.exp (-(b / 2))) ^ 2 * Real.exp (-(b / 2)) ^ 2 := by rw [h2']
      _ = ((Real.exp (b / 2) - Real.exp (-(b / 2))) * Real.exp (-(b / 2))) ^ 2 := (mul_pow _ _ 2).symm
      _ = (1 - Real.exp (-b)) ^ 2 := by rw [h1']
  rw [div_le_div_iff₀ (sq_pos_of_pos h1) (sq_pos_of_pos hb)]
  nlinarith [Real.exp_pos (-b)]

private lemma f1_ge_inv_sq_sub {b : ℝ} (hb0 : 0 < b) (_hb1 : b ≤ 1) :
    1 / b ^ 2 - 1 / b ≤ Real.exp (-b) / (1 - Real.exp (-b)) ^ 2 := by
  have h1 : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0))
  have hexp : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
  have hden : 1 - Real.exp (-b) ≤ b := by linarith
  have hsq : (1 - Real.exp (-b)) ^ 2 ≤ b ^ 2 := by nlinarith
  calc 1 / b ^ 2 - 1 / b
      = (1 - b) / b ^ 2 := by field_simp [hb0.ne']
    _ ≤ Real.exp (-b) / b ^ 2 := div_le_div_of_nonneg_right hexp (sq_nonneg b)
    _ ≤ Real.exp (-b) / (1 - Real.exp (-b)) ^ 2 :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos h1) hsq

private lemma f1_le_four_exp {b : ℝ} (hb : 1 ≤ b) :
    Real.exp (-b) / (1 - Real.exp (-b)) ^ 2 ≤ 4 * Real.exp (-b) := by
  have h2 : (2 : ℝ) ≤ Real.exp b := by
    have := Real.add_one_le_exp b; linarith
  have he : Real.exp (-b) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have h1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-b) := by linarith
  have hsq : (1 / 4 : ℝ) ≤ (1 - Real.exp (-b)) ^ 2 := by nlinarith
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < (1 - Real.exp (-b)) ^ 2)]
  nlinarith [Real.exp_pos (-b)]

private lemma f2_le_two_inv_cube_add {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 ≤
      2 / b ^ 3 + 1 / b ^ 2 := by
  have h1 : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0))
  have hsinh := exp_half_sub_neg_half_ge hb0.le
  have h1' : (Real.exp (b / 2) - Real.exp (-(b / 2))) * Real.exp (-(b / 2)) =
      1 - Real.exp (-b) := by
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
  have hden : b * Real.exp (-(b / 2)) ≤ 1 - Real.exp (-b) := by
    rw [← h1']; exact mul_le_mul_of_nonneg_right hsinh (Real.exp_pos _).le
  have hden3 : b ^ 3 * Real.exp (-(3 * b / 2)) ≤ (1 - Real.exp (-b)) ^ 3 := by
    have hpow := pow_le_pow_left₀ (by positivity) hden 3
    rw [mul_pow, ← Real.exp_nat_mul] at hpow
    rw [show (3 : ℕ) * -(b / 2) = -(3 * b / 2) by push_cast; ring] at hpow
    exact hpow
  have hnum : Real.exp (-b) * (1 + Real.exp (-b)) =
      (Real.exp (b / 2) + Real.exp (-(b / 2))) * Real.exp (-(3 * b / 2)) := by
    rw [add_mul, ← Real.exp_add, ← Real.exp_add, mul_add, mul_one, ← Real.exp_add]
    ring_nf
  have hehalf : Real.exp (b / 2) ≤ 1 + b := by
    have hneg : 1 - b / 2 ≤ Real.exp (-(b / 2)) := by linarith [Real.add_one_le_exp (-(b / 2))]
    have hpos : 0 < 1 - b / 2 := by linarith
    have hinv : Real.exp (b / 2) ≤ 1 / (1 - b / 2) := by
      have : Real.exp (b / 2) = (Real.exp (-(b / 2)))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [this, one_div]
      exact inv_anti₀ hpos hneg
    have hlin : 1 / (1 - b / 2) ≤ 1 + b := by
      rw [div_le_iff₀ hpos]; nlinarith
    linarith
  have hneghalf : Real.exp (-(b / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hsum : Real.exp (b / 2) + Real.exp (-(b / 2)) ≤ 2 + b := by linarith
  rw [hnum]
  calc (Real.exp (b / 2) + Real.exp (-(b / 2))) * Real.exp (-(3 * b / 2)) / (1 - Real.exp (-b)) ^ 3
      ≤ (2 + b) * Real.exp (-(3 * b / 2)) / (b ^ 3 * Real.exp (-(3 * b / 2))) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le)
          (by positivity) hden3
    _ = (2 + b) / b ^ 3 := by
        rw [mul_div_mul_right _ _ (Real.exp_pos _).ne']
    _ = 2 / b ^ 3 + 1 / b ^ 2 := by field_simp [hb0.ne']

private lemma f2_ge_two_inv_cube_sub {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    2 / b ^ 3 - 3 / b ^ 2 ≤
      Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 := by
  have h1 : 0 < 1 - Real.exp (-b) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb0))
  have hexp : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
  have hden : 1 - Real.exp (-b) ≤ b := by linarith
  have hden3 : (1 - Real.exp (-b)) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ h1.le hden 3
  have hnum : 2 - 3 * b ≤ Real.exp (-b) * (1 + Real.exp (-b)) := by
    have h1' : 0 ≤ 1 - b := by linarith
    have h2' : (1 - b) * (1 + (1 - b)) ≤ Real.exp (-b) * (1 + Real.exp (-b)) :=
      mul_le_mul hexp (by linarith) (by linarith) (Real.exp_pos _).le
    nlinarith
  calc 2 / b ^ 3 - 3 / b ^ 2
      = (2 - 3 * b) / b ^ 3 := by field_simp [hb0.ne']
    _ ≤ Real.exp (-b) * (1 + Real.exp (-b)) / b ^ 3 :=
        div_le_div_of_nonneg_right hnum (pow_nonneg hb0.le 3)
    _ ≤ Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos h1 3) hden3

private lemma f2_le_sixteen_exp {b : ℝ} (hb : 1 ≤ b) :
    Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 ≤ 16 * Real.exp (-b) := by
  have h2 : (2 : ℝ) ≤ Real.exp b := by
    have := Real.add_one_le_exp b; linarith
  have he : Real.exp (-b) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  have h1 : (1 / 2 : ℝ) ≤ 1 - Real.exp (-b) := by linarith
  have h3 : (1 / 8 : ℝ) ≤ (1 - Real.exp (-b)) ^ 3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1 3
    norm_num at hp
    exact hp
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < (1 - Real.exp (-b)) ^ 3)]
  nlinarith [Real.exp_pos (-b)]

private lemma exp_neg_le_fact_div {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-x) ≤ (Nat.factorial k : ℝ) / x ^ k := by
  have h := Real.pow_div_factorial_le_exp x hx.le k
  rw [Real.exp_neg, inv_eq_one_div]
  rw [div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx k)]
  have hfac : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  rw [div_le_iff₀ hfac] at h
  linarith

private lemma f1_le_480_div_pow5 {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) / (1 - Real.exp (-u)) ^ 2 ≤ 480 / u ^ 5 := by
  by_cases h1 : u ≤ 1
  · have hf := f1_le_inv_sq hu
    have hpow : u ^ 5 ≤ u ^ 2 := by
      have : u ^ 3 ≤ 1 := pow_le_one₀ hu.le h1
      nlinarith [sq_nonneg u]
    have hdiv : 1 / u ^ 2 ≤ 1 / u ^ 5 :=
      one_div_le_one_div_of_le (pow_pos hu 5) hpow
    have h480 : 1 / u ^ 5 ≤ 480 / u ^ 5 :=
      div_le_div_of_nonneg_right (by norm_num) (pow_nonneg hu.le 5)
    linarith
  · push Not at h1
    have hf := f1_le_four_exp h1.le
    have he := exp_neg_le_fact_div hu 5
    have hfac : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [hfac] at he
    have h4 : 4 * (120 / u ^ 5) = 480 / u ^ 5 := by ring
    linarith

private lemma tsum_odd_inv_cube :
    ∑' r : ℕ, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 = (7 / 8 : ℝ) * (riemannZeta 3).re := by
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ 3
  have hzeta := zeta_eq_tsum_one_div_nat_cpow (s := (3 : ℂ)) (by norm_num)
  have hsumm : Summable f := Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hre : (riemannZeta 3).re = ∑' n : ℕ, f n := by
    rw [hzeta]
    have h3 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
    have hterm : (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ (3 : ℂ)) =
        fun n : ℕ => (f n : ℂ) := by
      ext n; dsimp only [f]; rw [h3, Complex.cpow_natCast]; push_cast; rfl
    rw [hterm]
    have hhas : HasSum (fun n : ℕ => (f n : ℂ)) ((∑' n : ℕ, f n : ℝ) : ℂ) :=
      Complex.ofRealCLM.hasSum hsumm.hasSum
    rw [hhas.tsum_eq, Complex.ofReal_re]
  have he : Summable (fun k : ℕ => f (2 * k)) :=
    hsumm.comp_injective (fun a b h => by omega)
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hsumm.comp_injective (fun a b h => by omega)
  have hsplit := tsum_even_add_odd (f := f) he ho
  have heven : (∑' k : ℕ, f (2 * k)) = (1 / 8 : ℝ) * ∑' k : ℕ, f k := by
    rw [← tsum_mul_left]
    congr 1; ext k
    dsimp only [f]; push_cast; ring
  rw [heven] at hsplit
  rw [hre]
  change ∑' r : ℕ, f (2 * r + 1) = (7 / 8 : ℝ) * ∑' n : ℕ, f n
  linarith

private lemma zeta3_re_ge_one : (1 : ℝ) ≤ (riemannZeta 3).re := by
  have hodd := tsum_odd_inv_cube
  have hsumm : Summable fun r : ℕ => (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)
    exact h.comp_injective (fun a b hab => by omega)
  have hge : (1 : ℝ) ≤ ∑' r : ℕ, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 := by
    have := hsumm.le_tsum 0 (fun _ _ => by positivity)
    simpa using this
  linarith

private lemma hasSum_log_one_add_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun r : ℕ => 2 * u ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ))
      (Real.log ((1 + u) / (1 - u))) := by
  have h1 : HasSum (fun n : ℕ => u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 - u)) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      Real.hasSum_pow_div_log_of_abs_lt_one (by rw [abs_of_nonneg hu0]; exact hu1)
  have h2 : HasSum (fun n : ℕ => (-u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (-Real.log (1 + u)) := by
    have hraw := Real.hasSum_pow_div_log_of_abs_lt_one (x := -u) (by rw [abs_neg, abs_of_nonneg hu0]; exact hu1)
    rw [show 1 - -u = 1 + u by ring] at hraw
    simpa [Nat.cast_add, Nat.cast_one] using hraw
  let f : ℕ → ℝ := fun n => u ^ (n + 1) / ((n + 1 : ℕ) : ℝ) - (-u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ)
  have hsub : HasSum f (Real.log ((1 + u) / (1 - u))) := by
    have h := h1.sub h2
    have hval : -Real.log (1 - u) - -Real.log (1 + u) = Real.log ((1 + u) / (1 - u)) := by
      rw [Real.log_div (by linarith) (by linarith)]; ring
    rwa [hval] at h
  have hodd : ∀ r : ℕ, f (2 * r) = 2 * u ^ (2 * r + 1) / ((2 * r + 1 : ℕ) : ℝ) := by
    intro r
    dsimp only [f]
    rw [neg_pow, Odd.neg_one_pow ⟨r, rfl⟩]; ring
  have heven : ∀ r : ℕ, f (2 * r + 1) = 0 := by
    intro r
    dsimp only [f]
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, neg_pow, Even.neg_one_pow ⟨r + 1, by ring⟩]; ring
  have he : Summable (fun k : ℕ => f (2 * k)) := hsub.summable.comp_injective (fun a b h => by omega)
  have ho : Summable (fun k : ℕ => f (2 * k + 1)) := hsub.summable.comp_injective (fun a b h => by omega)
  have htot := tsum_even_add_odd (f := f) he ho
  rw [hsub.tsum_eq] at htot
  have hz : (∑' k : ℕ, f (2 * k + 1)) = 0 := by simp [heven]
  rw [hz, add_zero] at htot
  have hs := he.hasSum
  rw [htot] at hs
  exact hs.congr_fun fun r => (hodd r).symm

private lemma hasSum_two_u_div_one_sub_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun r : ℕ => 2 * u ^ (2 * r + 1)) (2 * u / (1 - u ^ 2)) := by
  have h := (hasSum_geometric_of_lt_one (sq_nonneg u) (by nlinarith)).mul_left (2 * u)
  have hval : 2 * u * (1 - u ^ 2)⁻¹ = 2 * u / (1 - u ^ 2) := by rw [div_eq_mul_inv]
  rw [hval] at h
  refine h.congr_fun fun r => ?_
  rw [pow_succ, pow_mul]; ring

/-! ### Section 3: Bounds on `S3fin`, `T3fin`, and `Vn` -/

private noncomputable def S3fin (n : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
    ((i * j * k : ℕ) : ℝ) * Real.exp (-a * ((i * j * k : ℕ) : ℝ))

private noncomputable def T3fin (n : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
    ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-a * ((i * j * k : ℕ) : ℝ))

private lemma finset_sum_inv_sq_tail_le (K n : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Icc (K + 1) n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have hsumm : Summable fun j : ℕ => (1 : ℝ) / ((j + K + 1 : ℕ) : ℝ) ^ 2 := by
    have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    exact h.comp_injective (fun a b hab => by omega)
  by_cases hkn : K < n
  · have heq : ∑ j ∈ Finset.Icc (K + 1) n, (1 : ℝ) / (j : ℝ) ^ 2 =
        ∑ r ∈ Finset.range (n - K), (1 : ℝ) / ((r + K + 1 : ℕ) : ℝ) ^ 2 := by
      refine Finset.sum_nbij (fun j => j - (K + 1)) ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab; omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_range] at hr
        exact ⟨r + K + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        congr 2
        exact_mod_cast (by omega : j = j - (K + 1) + K + 1)
    rw [heq]
    exact le_trans (hsumm.sum_le_tsum _ fun _ _ => by positivity) (sum_inv_sq_tail_le K hK)
  · have hemp : Finset.Icc (K + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

private lemma sum_inv_sq_gt_M (n M : ℕ) (hM : 1 ≤ M) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      (if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0) ≤
      (2 / (M : ℝ)) * (Real.log (M : ℝ) + 2) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      (∑ j ∈ Finset.Icc 1 n, if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0) ≤
      if i ≤ M then (2 / (M : ℝ)) * (1 / (i : ℝ)) else 2 * (1 / (i : ℝ) ^ 2) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    split_ifs with him
    · have hK : 1 ≤ M / i := Nat.div_pos him hi.1
      have hsub : (∑ j ∈ Finset.Icc 1 n,
          if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0) ≤
          (1 / (i : ℝ) ^ 2) * ∑ j ∈ Finset.Icc (M / i + 1) n, (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        have hss : (Finset.Icc 1 n).filter (fun j => M < i * j) ⊆ Finset.Icc (M / i + 1) n := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          rw [Finset.mem_Icc]
          refine ⟨?_, hj.1.2⟩
          by_contra hlt
          push Not at hlt
          have hle : j ≤ M / i := by omega
          have : i * j ≤ i * (M / i) := Nat.mul_le_mul_left i hle
          have : i * (M / i) ≤ M := Nat.mul_div_le M i
          omega
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hss fun _ _ _ => by positivity) ?_
        refine le_of_eq (Finset.sum_congr rfl fun j _ => by ring)
      have htail := finset_sum_inv_sq_tail_le (M / i) n hK
      have hKge : (M : ℝ) / (2 * (i : ℝ)) ≤ ((M / i : ℕ) : ℝ) := by
        have hlt : M < (M / i + 1) * i := by
          have := Nat.lt_div_mul_add (a := M) (b := i) (by omega); linarith
        have hle2 : M / i + 1 ≤ 2 * (M / i) := by omega
        have hMle : M ≤ 2 * (M / i) * i := le_trans (le_of_lt hlt) (Nat.mul_le_mul_right i hle2)
        have hMleR : (M : ℝ) ≤ 2 * ((M / i : ℕ) : ℝ) * (i : ℝ) := by exact_mod_cast hMle
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hinvK : 1 / ((M / i : ℕ) : ℝ) ≤ 2 * (i : ℝ) / (M : ℝ) := by
        have hKpos : (0 : ℝ) < ((M / i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_le_div_iff₀ hKpos hMpos]
        rw [div_le_iff₀ (by positivity)] at hKge
        linarith
      calc (∑ j ∈ Finset.Icc 1 n, if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0)
          ≤ (1 / (i : ℝ) ^ 2) * (1 / ((M / i : ℕ) : ℝ)) :=
            le_trans hsub (mul_le_mul_of_nonneg_left htail (by positivity))
        _ ≤ (1 / (i : ℝ) ^ 2) * (2 * (i : ℝ) / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left hinvK (by positivity)
        _ = (2 / (M : ℝ)) * (1 / (i : ℝ)) := by field_simp [hipos.ne', hMpos.ne']
    · calc (∑ j ∈ Finset.Icc 1 n, if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0)
          ≤ ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs <;> [exact le_refl _; positivity]
        _ = (1 / (i : ℝ) ^ 2) * ∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ (1 / (i : ℝ) ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left (finset_sum_inv_sq_le n) (by positivity)
        _ = 2 * (1 / (i : ℝ) ^ 2) := by ring
  have hsplit := Finset.sum_le_sum hterm
  have hsum_ite : (∑ i ∈ Finset.Icc 1 n,
      if i ≤ M then (2 / (M : ℝ)) * (1 / (i : ℝ)) else 2 * (1 / (i : ℝ) ^ 2)) ≤
      (2 / (M : ℝ)) * (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ)) +
        2 * (∑ i ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (i : ℝ) ^ 2) := by
    rw [Finset.sum_ite, Finset.mul_sum, Finset.mul_sum]
    refine add_le_add ?_ ?_
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact Finset.mem_Icc.mpr ⟨hi.1.1, hi.2⟩
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
      exact Finset.mem_Icc.mpr ⟨by omega, hi.1.2⟩
  have hH := harmonic_le_log_add_one M hM
  have hT := finset_sum_inv_sq_tail_le M n hM
  calc ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        (if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0)
      ≤ (2 / (M : ℝ)) * (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ)) +
          2 * (∑ i ∈ Finset.Icc (M + 1) n, (1 : ℝ) / (i : ℝ) ^ 2) := le_trans hsplit hsum_ite
    _ ≤ (2 / (M : ℝ)) * (Real.log (M : ℝ) + 1) + 2 * (1 / (M : ℝ)) := by
          gcongr
    _ = (2 / (M : ℝ)) * (Real.log (M : ℝ) + 2) := by ring

private lemma S3fin_le_crude (n : ℕ) {a : ℝ} (ha : 0 < a) :
    S3fin n a ≤ 48 / a ^ 3 := by
  unfold S3fin
  calc ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        ((i * j * k : ℕ) : ℝ) * Real.exp (-a * ((i * j * k : ℕ) : ℝ))
      ≤ ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        (6 / a ^ 3) * ((1 / (i : ℝ) ^ 2) * ((1 / (j : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hi hj hk
          have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
          have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm : (0 : ℝ) < ((i * j * k : ℕ) : ℝ) := by push_cast; positivity
          have he := exp_neg_le_fact_div (mul_pos ha hm) 3
          have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
          rw [hfac] at he
          have hneg : -a * ((i * j * k : ℕ) : ℝ) = -(a * ((i * j * k : ℕ) : ℝ)) := by ring
          rw [hneg]
          calc ((i * j * k : ℕ) : ℝ) * Real.exp (-(a * ((i * j * k : ℕ) : ℝ)))
              ≤ ((i * j * k : ℕ) : ℝ) * (6 / (a * ((i * j * k : ℕ) : ℝ)) ^ 3) :=
                mul_le_mul_of_nonneg_left he hm.le
            _ = (6 / a ^ 3) * ((1 / (i : ℝ) ^ 2) * ((1 / (j : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2))) := by
                push_cast; field_simp [ha.ne', hip.ne', hjp.ne', hkp.ne']
    _ = (6 / a ^ 3) * (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
          (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ (6 / a ^ 3) * 2 * 2 * 2 := by
          have h := finset_sum_inv_sq_le n
          have h0 : 0 ≤ ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h1 : (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
              (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 2 * 2 := by nlinarith
          have h2 : (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
              (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) *
              (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 * 2 * 2 := by nlinarith
          have hpos : 0 ≤ 6 / a ^ 3 := by positivity
          nlinarith
    _ = 48 / a ^ 3 := by ring

private lemma T3fin_le_crude (n : ℕ) {a : ℝ} (ha : 0 < a) :
    T3fin n a ≤ 192 / a ^ 4 := by
  unfold T3fin
  calc ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-a * ((i * j * k : ℕ) : ℝ))
      ≤ ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        (24 / a ^ 4) * ((1 / (i : ℝ) ^ 2) * ((1 / (j : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hi hj hk
          have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
          have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hm : (0 : ℝ) < ((i * j * k : ℕ) : ℝ) := by push_cast; positivity
          have he := exp_neg_le_fact_div (mul_pos ha hm) 4
          have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
          rw [hfac] at he
          have hneg : -a * ((i * j * k : ℕ) : ℝ) = -(a * ((i * j * k : ℕ) : ℝ)) := by ring
          rw [hneg]
          calc ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-(a * ((i * j * k : ℕ) : ℝ)))
              ≤ ((i * j * k : ℕ) : ℝ) ^ 2 * (24 / (a * ((i * j * k : ℕ) : ℝ)) ^ 4) :=
                mul_le_mul_of_nonneg_left he (sq_nonneg _)
            _ = (24 / a ^ 4) * ((1 / (i : ℝ) ^ 2) * ((1 / (j : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2))) := by
                push_cast; field_simp [ha.ne', hip.ne', hjp.ne', hkp.ne']
    _ = (24 / a ^ 4) * (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
          (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ (24 / a ^ 4) * 2 * 2 * 2 := by
          have h := finset_sum_inv_sq_le n
          have h0 : 0 ≤ ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h1 : (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
              (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 2 * 2 := by nlinarith
          have h2 : (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
              (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) *
              (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 * 2 * 2 := by nlinarith
          have hpos : 0 ≤ 24 / a ^ 4 := by positivity
          nlinarith
    _ = 192 / a ^ 4 := by ring

private lemma sum_k_exp_le_f1 (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.exp (-b * (k : ℝ)) ≤
      Real.exp (-b) / (1 - Real.exp (-b)) ^ 2 := by
  have hu0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hu1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have hs := hasSum_nat_mul_pow hu0 hu1
  rw [← hs.tsum_eq]
  have heq : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.exp (-b * (k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (Real.exp (-b)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  rw [heq]
  exact hs.summable.sum_le_tsum _ fun k _ => mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hu0 k)

private lemma sum_k_sq_exp_le_f2 (n : ℕ) {b : ℝ} (hb : 0 < b) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * Real.exp (-b * (k : ℝ)) ≤
      Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 := by
  have hu0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hu1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have hs := hasSum_nat_sq_mul_pow hu0 hu1
  rw [← hs.tsum_eq]
  have heq : ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * Real.exp (-b * (k : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * (Real.exp (-b)) ^ k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  rw [heq]
  exact hs.summable.sum_le_tsum _ fun k _ => mul_nonneg (sq_nonneg _) (pow_nonneg hu0 k)

private lemma sum_k_exp_ge_f1_sub (n : ℕ) (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    Real.exp (-b) / (1 - Real.exp (-b)) ^ 2 - 6 / (b ^ 3 * (n : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.exp (-b * (k : ℝ)) := by
  have hu0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hu1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have hs := hasSum_nat_mul_pow hu0 hu1
  have hsplit : (∑ k ∈ Finset.range (n + 1), (k : ℝ) * Real.exp (-b) ^ k) +
      (∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) * Real.exp (-b) ^ (j + n + 1)) =
      Real.exp (-b) / (1 - Real.exp (-b)) ^ 2 := by
    have hshift := (hasSum_nat_add_iff' (n + 1)).mpr hs
    have h := hshift.tsum_eq
    have heq : (fun j : ℕ => ((j + (n + 1) : ℕ) : ℝ) * Real.exp (-b) ^ (j + (n + 1))) =
        fun j : ℕ => ((j + n + 1 : ℕ) : ℝ) * Real.exp (-b) ^ (j + n + 1) := by
      ext j; rw [Nat.add_assoc]
    rw [heq] at h
    linarith
  have hrange : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * Real.exp (-b) ^ k =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.exp (-b * (k : ℝ)) := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n + 1)]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := rfl
    rw [hIco]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  have htail_le : ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) * Real.exp (-b) ^ (j + n + 1) ≤
      6 / (b ^ 3 * (n : ℝ)) := by
    have hsumm_rhs : Summable fun j : ℕ => (6 / b ^ 3) * ((1 : ℝ) / ((j + n + 1 : ℕ) : ℝ) ^ 2) := by
      have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (fun a b hab => by dsimp only at hab; omega : Function.Injective (fun j => j + n + 1))
      exact h.mul_left (6 / b ^ 3)
    have hpt : ∀ j : ℕ, ((j + n + 1 : ℕ) : ℝ) * Real.exp (-b) ^ (j + n + 1) ≤
        (6 / b ^ 3) * ((1 : ℝ) / ((j + n + 1 : ℕ) : ℝ) ^ 2) := by
      intro j
      set m : ℕ := j + n + 1
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have he := exp_neg_le_fact_div (mul_pos hb hmpos) 3
      have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac] at he
      have hpow : Real.exp (-b) ^ m = Real.exp (-(b * (m : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      calc (m : ℝ) * Real.exp (-(b * (m : ℝ)))
          ≤ (m : ℝ) * (6 / (b * (m : ℝ)) ^ 3) := mul_le_mul_of_nonneg_left he hmpos.le
        _ = (6 / b ^ 3) * ((1 : ℝ) / (m : ℝ) ^ 2) := by field_simp [hb.ne', hmpos.ne']
    have hsumm_lhs : Summable fun j : ℕ => ((j + n + 1 : ℕ) : ℝ) * Real.exp (-b) ^ (j + n + 1) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hpt hsumm_rhs
    calc ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) * Real.exp (-b) ^ (j + n + 1)
        ≤ ∑' j : ℕ, (6 / b ^ 3) * ((1 : ℝ) / ((j + n + 1 : ℕ) : ℝ) ^ 2) :=
          hsumm_lhs.tsum_le_tsum hpt hsumm_rhs
      _ = (6 / b ^ 3) * ∑' j : ℕ, (1 : ℝ) / ((j + n + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ (6 / b ^ 3) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le n hn) (by positivity)
      _ = 6 / (b ^ 3 * (n : ℝ)) := by ring
  linarith

private lemma sum_k_sq_exp_ge_f2_sub (n : ℕ) (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 - 24 / (b ^ 4 * (n : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * Real.exp (-b * (k : ℝ)) := by
  have hu0 : 0 ≤ Real.exp (-b) := (Real.exp_pos _).le
  have hu1 : Real.exp (-b) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb)
  have hs := hasSum_nat_sq_mul_pow hu0 hu1
  have hsplit : (∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * Real.exp (-b) ^ k) +
      (∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b) ^ (j + n + 1)) =
      Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3 := by
    have hshift := (hasSum_nat_add_iff' (n + 1)).mpr hs
    have h := hshift.tsum_eq
    have heq : (fun j : ℕ => ((j + (n + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-b) ^ (j + (n + 1))) =
        fun j : ℕ => ((j + n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b) ^ (j + n + 1) := by
      ext j; rw [Nat.add_assoc]
    rw [heq] at h
    linarith
  have hrange : ∑ k ∈ Finset.range (n + 1), (k : ℝ) ^ 2 * Real.exp (-b) ^ k =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * Real.exp (-b * (k : ℝ)) := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < n + 1)]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_add]
    have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := rfl
    rw [hIco]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Real.exp_nat_mul]; congr 2; ring
  have htail_le : ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b) ^ (j + n + 1) ≤
      24 / (b ^ 4 * (n : ℝ)) := by
    have hsumm_rhs : Summable fun j : ℕ => (24 / b ^ 4) * ((1 : ℝ) / ((j + n + 1 : ℕ) : ℝ) ^ 2) := by
      have h := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (fun a b hab => by dsimp only at hab; omega : Function.Injective (fun j => j + n + 1))
      exact h.mul_left (24 / b ^ 4)
    have hpt : ∀ j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b) ^ (j + n + 1) ≤
        (24 / b ^ 4) * ((1 : ℝ) / ((j + n + 1 : ℕ) : ℝ) ^ 2) := by
      intro j
      set m : ℕ := j + n + 1
      have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
      have he := exp_neg_le_fact_div (mul_pos hb hmpos) 4
      have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfac] at he
      have hpow : Real.exp (-b) ^ m = Real.exp (-(b * (m : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      calc (m : ℝ) ^ 2 * Real.exp (-(b * (m : ℝ)))
          ≤ (m : ℝ) ^ 2 * (24 / (b * (m : ℝ)) ^ 4) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
        _ = (24 / b ^ 4) * ((1 : ℝ) / (m : ℝ) ^ 2) := by field_simp [hb.ne', hmpos.ne']
    have hsumm_lhs : Summable fun j : ℕ => ((j + n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b) ^ (j + n + 1) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hpt hsumm_rhs
    calc ∑' j : ℕ, ((j + n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-b) ^ (j + n + 1)
        ≤ ∑' j : ℕ, (24 / b ^ 4) * ((1 : ℝ) / ((j + n + 1 : ℕ) : ℝ) ^ 2) :=
          hsumm_lhs.tsum_le_tsum hpt hsumm_rhs
      _ = (24 / b ^ 4) * ∑' j : ℕ, (1 : ℝ) / ((j + n + 1 : ℕ) : ℝ) ^ 2 := tsum_mul_left
      _ ≤ (24 / b ^ 4) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le n hn) (by positivity)
      _ = 24 / (b ^ 4 * (n : ℝ)) := by ring
  linarith

private lemma floor_inv_props {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    2 ≤ Nat.floor (1 / a) ∧
    (1 / (2 * a) ≤ (Nat.floor (1 / a) : ℝ)) ∧
    ((Nat.floor (1 / a) : ℝ) ≤ 1 / a) ∧
    (0 ≤ Real.log (1 / a)) ∧
    (Real.log (Nat.floor (1 / a) : ℝ) ≤ Real.log (1 / a)) ∧
    (Real.log (1 / a) - 1 ≤ Real.log (Nat.floor (1 / a) : ℝ)) := by
  set M := Nat.floor (1 / a)
  have h2le : (2 : ℝ) ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
  have hM2 : 2 ≤ M := Nat.le_floor h2le
  have hMle : (M : ℝ) ≤ 1 / a := Nat.floor_le (by positivity)
  have hMlt : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
  have hMge : 1 / (2 * a) ≤ (M : ℝ) := by
    have h1 : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      linarith
    have : 1 / a ≤ 2 * (M : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ha0] at this
    linarith
  have hlog0 : 0 ≤ Real.log (1 / a) := Real.log_nonneg (by linarith)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogle : Real.log (M : ℝ) ≤ Real.log (1 / a) := Real.log_le_log hMpos hMle
  have hlogge : Real.log (1 / a) - 1 ≤ Real.log (M : ℝ) := by
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h1 : Real.log (1 / (2 * a)) ≤ Real.log (M : ℝ) := Real.log_le_log (by positivity) hMge
    have h2 : Real.log (1 / (2 * a)) = Real.log (1 / a) - Real.log 2 := by
      rw [show 1 / (2 * a) = (1 / a) / 2 by ring, Real.log_div (by positivity) (by norm_num)]
    linarith
  exact ⟨hM2, hMge, hMle, hlog0, hlogle, hlogge⟩

private lemma S3fin_le_small (n : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    S3fin n a ≤ (Real.log (1 / a) ^ 2 / 2 + 100 * (Real.log (1 / a) + 2)) / a ^ 2 := by
  obtain ⟨hM2, hMge, hMle, hlog0, hlogle, _⟩ := floor_inv_props ha0 ha1
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_inv : 2 / (M : ℝ) ≤ 4 * a := by
    rw [div_le_iff₀ hMpos]
    rw [div_le_iff₀ (by positivity)] at hMge
    linarith
  have hstep1 : S3fin n a ≤
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        ((i * j : ℕ) : ℝ) * (Real.exp (-(a * ((i * j : ℕ) : ℝ))) /
          (1 - Real.exp (-(a * ((i * j : ℕ) : ℝ)))) ^ 2) := by
    unfold S3fin
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hi hj
    have hijp : (0 : ℝ) < ((i * j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hfactor : ∑ k ∈ Finset.Icc 1 n, ((i * j * k : ℕ) : ℝ) * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) =
        ((i * j : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.exp (-(a * ((i * j : ℕ) : ℝ)) * (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; rw [show -a * ((i : ℝ) * (j : ℝ) * (k : ℝ)) = -(a * ((i : ℝ) * (j : ℝ))) * (k : ℝ) by ring]; ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left (sum_k_exp_le_f1 n (mul_pos ha0 hijp)) hijp.le
  have hstep2 : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
      ((i * j : ℕ) : ℝ) * (Real.exp (-(a * ((i * j : ℕ) : ℝ))) /
          (1 - Real.exp (-(a * ((i * j : ℕ) : ℝ)))) ^ 2) ≤
      (if i * j ≤ M then (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) else 0) +
      (if M < i * j then (24 / a ^ 3) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2)) else 0) := by
    intro i hi j hj
    rw [Finset.mem_Icc] at hi hj
    have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hijp : (0 : ℝ) < ((i * j : ℕ) : ℝ) := by push_cast; positivity
    set b := a * ((i * j : ℕ) : ℝ)
    have hb : 0 < b := mul_pos ha0 hijp
    by_cases hle : i * j ≤ M
    · have hnot : ¬ M < i * j := by omega
      simp only [hle, ↓reduceIte, hnot, add_zero]
      calc ((i * j : ℕ) : ℝ) * (Real.exp (-b) / (1 - Real.exp (-b)) ^ 2)
          ≤ ((i * j : ℕ) : ℝ) * (1 / b ^ 2) := mul_le_mul_of_nonneg_left (f1_le_inv_sq hb) hijp.le
        _ = (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) := by
            dsimp only [b]; push_cast; field_simp [ha0.ne', hip.ne', hjp.ne']
    · have hgt : M < i * j := by omega
      simp only [hle, ↓reduceIte, hgt, zero_add]
      have hb1 : 1 ≤ b := by
        have h1 : (M : ℝ) + 1 ≤ ((i * j : ℕ) : ℝ) := by exact_mod_cast hgt
        have h2 : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
        have h3 : 1 / a ≤ ((i * j : ℕ) : ℝ) := by linarith
        rw [div_le_iff₀ ha0] at h3
        dsimp only [b]; linarith
      have hf := f1_le_four_exp hb1
      have he := exp_neg_le_fact_div hb 3
      have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfac] at he
      calc ((i * j : ℕ) : ℝ) * (Real.exp (-b) / (1 - Real.exp (-b)) ^ 2)
          ≤ ((i * j : ℕ) : ℝ) * (24 / b ^ 3) :=
            mul_le_mul_of_nonneg_left (by linarith [show 4 * (6 / b ^ 3) = 24 / b ^ 3 by ring]) hijp.le
        _ = (24 / a ^ 3) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2)) := by
            dsimp only [b]; push_cast; field_simp [ha0.ne', hip.ne', hjp.ne']
  have hregA : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      if i * j ≤ M then (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) else 0) ≤
      (1 / a ^ 2) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) := by
    have h1 : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        if i * j ≤ M then (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) else 0) ≤
        (1 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) := by
      have hterm : ∀ i ∈ Finset.Icc 1 n,
          (∑ j ∈ Finset.Icc 1 n, if i * j ≤ M then (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) else 0) ≤
          if i ≤ M then (1 / a ^ 2) * ((1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) else 0 := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        split_ifs with him
        · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
          have hss : (Finset.Icc 1 n).filter (fun j => i * j ≤ M) ⊆ Finset.Icc 1 (M / i) := by
            intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj
            rw [Finset.mem_Icc]
            exact ⟨hj.1.1, (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by rw [mul_comm]; exact hj.2)⟩
          exact Finset.sum_le_sum_of_subset_of_nonneg hss fun _ _ _ => by positivity
        · apply le_of_eq
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hnot : ¬ i * j ≤ M := by
            have : i ≤ i * j := Nat.le_mul_of_pos_right i (by omega)
            omega
          simp [hnot]
      calc (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
            if i * j ≤ M then (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) else 0)
          ≤ ∑ i ∈ Finset.Icc 1 n,
              if i ≤ M then (1 / a ^ 2) * ((1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) else 0 :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.Icc 1 M, (1 / a ^ 2) * ((1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
            exact Finset.mem_Icc.mpr ⟨hi.1.1, hi.2⟩
        _ = (1 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) := by
            rw [Finset.mul_sum]
    have hH2 := (H2_bounds M hM1).2
    have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    have hsq : Real.log (M : ℝ) ^ 2 ≤ Real.log (1 / a) ^ 2 := by nlinarith
    have h3 : Real.log (M : ℝ) ^ 2 / 2 + 2 * Real.log (M : ℝ) + 2 ≤
        Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2 := by linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans hH2 h3) (by positivity))
  have hregB : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      if M < i * j then (24 / a ^ 3) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2)) else 0) ≤
      (96 * (Real.log (1 / a) + 2)) / a ^ 2 := by
    have hpull : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        if M < i * j then (24 / a ^ 3) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2)) else 0) =
        (24 / a ^ 3) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          (if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [hpull]
    have hgt := sum_inv_sq_gt_M n M hM1
    have hlogM0 : 0 ≤ Real.log (M : ℝ) + 2 := by linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
    calc (24 / a ^ 3) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          (if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0)
        ≤ (24 / a ^ 3) * ((2 / (M : ℝ)) * (Real.log (M : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hgt (by positivity)
      _ ≤ (24 / a ^ 3) * ((4 * a) * (Real.log (1 / a) + 2)) := by
          gcongr
      _ = (96 * (Real.log (1 / a) + 2)) / a ^ 2 := by field_simp [ha0.ne']; ring
  have hcomb : S3fin n a ≤
      (1 / a ^ 2) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) +
      (96 * (Real.log (1 / a) + 2)) / a ^ 2 := by
    have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep2 i hi j hj
    simp_rw [Finset.sum_add_distrib] at hsum
    linarith
  have hfinal : (1 / a ^ 2) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) +
      (96 * (Real.log (1 / a) + 2)) / a ^ 2 ≤
      (Real.log (1 / a) ^ 2 / 2 + 100 * (Real.log (1 / a) + 2)) / a ^ 2 := by
    have : (1 / a ^ 2) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) +
        (96 * (Real.log (1 / a) + 2)) / a ^ 2 =
        (Real.log (1 / a) ^ 2 / 2 + 98 * Real.log (1 / a) + 194) / a ^ 2 := by ring
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
    linarith
  exact le_trans hcomb hfinal

private lemma T3fin_le_small (n : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) :
    T3fin n a ≤ (Real.log (1 / a) ^ 2 + 1600 * (Real.log (1 / a) + 2)) / a ^ 3 := by
  obtain ⟨hM2, hMge, hMle, hlog0, hlogle, _⟩ := floor_inv_props ha0 ha1
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_inv : 2 / (M : ℝ) ≤ 4 * a := by
    rw [div_le_iff₀ hMpos]
    rw [div_le_iff₀ (by positivity)] at hMge
    linarith
  have hstep1 : T3fin n a ≤
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        ((i * j : ℕ) : ℝ) ^ 2 * (Real.exp (-(a * ((i * j : ℕ) : ℝ))) *
          (1 + Real.exp (-(a * ((i * j : ℕ) : ℝ)))) /
          (1 - Real.exp (-(a * ((i * j : ℕ) : ℝ)))) ^ 3) := by
    unfold T3fin
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Icc] at hi hj
    have hijp : (0 : ℝ) < ((i * j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hfactor : ∑ k ∈ Finset.Icc 1 n, ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-a * ((i * j * k : ℕ) : ℝ)) =
        ((i * j : ℕ) : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * Real.exp (-(a * ((i * j : ℕ) : ℝ)) * (k : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; rw [show -a * ((i : ℝ) * (j : ℝ) * (k : ℝ)) = -(a * ((i : ℝ) * (j : ℝ))) * (k : ℝ) by ring]; ring
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left (sum_k_sq_exp_le_f2 n (mul_pos ha0 hijp)) (sq_nonneg _)
  have hstep2 : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
      ((i * j : ℕ) : ℝ) ^ 2 * (Real.exp (-(a * ((i * j : ℕ) : ℝ))) *
          (1 + Real.exp (-(a * ((i * j : ℕ) : ℝ)))) /
          (1 - Real.exp (-(a * ((i * j : ℕ) : ℝ)))) ^ 3) ≤
      (if i * j ≤ M then (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) + 1 / a ^ 2 else 0) +
      (if M < i * j then (384 / a ^ 4) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2)) else 0) := by
    intro i hi j hj
    rw [Finset.mem_Icc] at hi hj
    have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hijp : (0 : ℝ) < ((i * j : ℕ) : ℝ) := by push_cast; positivity
    set b := a * ((i * j : ℕ) : ℝ)
    have hb : 0 < b := mul_pos ha0 hijp
    by_cases hle : i * j ≤ M
    · have hnot : ¬ M < i * j := by omega
      simp only [hle, ↓reduceIte, hnot, add_zero]
      have hb1 : b ≤ 1 := by
        have h1 : ((i * j : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hle
        have h2 : ((i * j : ℕ) : ℝ) ≤ 1 / a := le_trans h1 hMle
        rw [le_div_iff₀ ha0] at h2
        dsimp only [b]; linarith
      calc ((i * j : ℕ) : ℝ) ^ 2 * (Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3)
          ≤ ((i * j : ℕ) : ℝ) ^ 2 * (2 / b ^ 3 + 1 / b ^ 2) :=
            mul_le_mul_of_nonneg_left (f2_le_two_inv_cube_add hb hb1) (sq_nonneg _)
        _ = (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) + 1 / a ^ 2 := by
            dsimp only [b]; push_cast; field_simp [ha0.ne', hip.ne', hjp.ne']
    · have hgt : M < i * j := by omega
      simp only [hle, ↓reduceIte, hgt, zero_add]
      have hb1 : 1 ≤ b := by
        have h1 : (M : ℝ) + 1 ≤ ((i * j : ℕ) : ℝ) := by exact_mod_cast hgt
        have h2 : 1 / a < (M : ℝ) + 1 := Nat.lt_floor_add_one (1 / a)
        have h3 : 1 / a ≤ ((i * j : ℕ) : ℝ) := by linarith
        rw [div_le_iff₀ ha0] at h3
        dsimp only [b]; linarith
      have hf := f2_le_sixteen_exp hb1
      have he := exp_neg_le_fact_div hb 4
      have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [hfac] at he
      calc ((i * j : ℕ) : ℝ) ^ 2 * (Real.exp (-b) * (1 + Real.exp (-b)) / (1 - Real.exp (-b)) ^ 3)
          ≤ ((i * j : ℕ) : ℝ) ^ 2 * (384 / b ^ 4) :=
            mul_le_mul_of_nonneg_left (by linarith [show 16 * (24 / b ^ 4) = 384 / b ^ 4 by ring]) (sq_nonneg _)
        _ = (384 / a ^ 4) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2)) := by
            dsimp only [b]; push_cast; field_simp [ha0.ne', hip.ne', hjp.ne']
  have hcount : ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ) ≤ (1 / a) * (Real.log (1 / a) + 1) := by
    calc ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ)
        ≤ ∑ i ∈ Finset.Icc 1 M, (M : ℝ) * (1 / (i : ℝ)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [mul_one_div, le_div_iff₀ hip]
          exact_mod_cast Nat.div_mul_le_self M i
      _ = (M : ℝ) * ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) := by rw [Finset.mul_sum]
      _ ≤ (1 / a) * (Real.log (1 / a) + 1) := by
          have hH := harmonic_le_log_add_one M hM1
          have : ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ≤ Real.log (1 / a) + 1 := by linarith
          gcongr
  have hregA : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      if i * j ≤ M then (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) + 1 / a ^ 2 else 0) ≤
      (2 / a ^ 3) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) +
        (Real.log (1 / a) + 1) / a ^ 3 := by
    have h1 : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        if i * j ≤ M then (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) + 1 / a ^ 2 else 0) ≤
        ∑ i ∈ Finset.Icc 1 M, ((2 / a ^ 3) * ((1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) +
          (1 / a ^ 2) * ((M / i : ℕ) : ℝ)) := by
      have hterm : ∀ i ∈ Finset.Icc 1 n,
          (∑ j ∈ Finset.Icc 1 n,
            if i * j ≤ M then (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) + 1 / a ^ 2 else 0) ≤
          if i ≤ M then (2 / a ^ 3) * ((1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) +
            (1 / a ^ 2) * ((M / i : ℕ) : ℝ) else 0 := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        split_ifs with him
        · rw [← Finset.sum_filter]
          have hss : (Finset.Icc 1 n).filter (fun j => i * j ≤ M) ⊆ Finset.Icc 1 (M / i) := by
            intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj
            rw [Finset.mem_Icc]
            exact ⟨hj.1.1, (Nat.le_div_iff_mul_le (by omega : 0 < i)).mpr (by rw [mul_comm]; exact hj.2)⟩
          calc ∑ j ∈ (Finset.Icc 1 n).filter (fun j => i * j ≤ M),
                ((2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) + 1 / a ^ 2)
              ≤ ∑ j ∈ Finset.Icc 1 (M / i),
                  ((2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) + 1 / a ^ 2) :=
                Finset.sum_le_sum_of_subset_of_nonneg hss fun _ _ _ => by positivity
            _ = (2 / a ^ 3) * ((1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) +
                (1 / a ^ 2) * ((M / i : ℕ) : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
                  Nat.card_Icc, nsmul_eq_mul]
                have hcard : M / i + 1 - 1 = M / i := Nat.add_sub_cancel _ 1
                rw [hcard]; ring
        · apply le_of_eq
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hnot : ¬ i * j ≤ M := by
            have : i ≤ i * j := Nat.le_mul_of_pos_right i (by omega)
            omega
          simp [hnot]
      calc (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
            if i * j ≤ M then (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) + 1 / a ^ 2 else 0)
          ≤ ∑ i ∈ Finset.Icc 1 n,
              if i ≤ M then (2 / a ^ 3) * ((1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) +
                (1 / a ^ 2) * ((M / i : ℕ) : ℝ) else 0 := Finset.sum_le_sum hterm
        _ ≤ ∑ i ∈ Finset.Icc 1 M,
              ((2 / a ^ 3) * ((1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ))) +
                (1 / a ^ 2) * ((M / i : ℕ) : ℝ)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
            intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
            exact Finset.mem_Icc.mpr ⟨hi.1.1, hi.2⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have hH2 := (H2_bounds M hM1).2
    have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    have hsq : Real.log (M : ℝ) ^ 2 ≤ Real.log (1 / a) ^ 2 := by nlinarith
    have hA1 : (2 / a ^ 3) * ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) ≤
        (2 / a ^ 3) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hA2 : (1 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ) ≤ (Real.log (1 / a) + 1) / a ^ 3 := by
      calc (1 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ)
          ≤ (1 / a ^ 2) * ((1 / a) * (Real.log (1 / a) + 1)) :=
            mul_le_mul_of_nonneg_left hcount (by positivity)
        _ = (Real.log (1 / a) + 1) / a ^ 3 := by ring
    linarith
  have hregB : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
      if M < i * j then (384 / a ^ 4) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2)) else 0) ≤
      (1536 * (Real.log (1 / a) + 2)) / a ^ 3 := by
    have hpull : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        if M < i * j then (384 / a ^ 4) * ((1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2)) else 0) =
        (384 / a ^ 4) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          (if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0) := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [hpull]
    have hgt := sum_inv_sq_gt_M n M hM1
    have hlogM0 : 0 ≤ Real.log (M : ℝ) + 2 := by linarith [Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ (M : ℝ))]
    calc (384 / a ^ 4) * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          (if M < i * j then (1 : ℝ) / ((i : ℝ) ^ 2 * (j : ℝ) ^ 2) else 0)
        ≤ (384 / a ^ 4) * ((2 / (M : ℝ)) * (Real.log (M : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hgt (by positivity)
      _ ≤ (384 / a ^ 4) * ((4 * a) * (Real.log (1 / a) + 2)) := by gcongr
      _ = (1536 * (Real.log (1 / a) + 2)) / a ^ 3 := by field_simp [ha0.ne']; ring
  have hcomb : T3fin n a ≤
      (2 / a ^ 3) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) +
      (Real.log (1 / a) + 1) / a ^ 3 +
      (1536 * (Real.log (1 / a) + 2)) / a ^ 3 := by
    have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hstep2 i hi j hj
    simp_rw [Finset.sum_add_distrib] at hsum
    linarith
  have hfinal : (2 / a ^ 3) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) +
      (Real.log (1 / a) + 1) / a ^ 3 +
      (1536 * (Real.log (1 / a) + 2)) / a ^ 3 ≤
      (Real.log (1 / a) ^ 2 + 1600 * (Real.log (1 / a) + 2)) / a ^ 3 := by
    have : (2 / a ^ 3) * (Real.log (1 / a) ^ 2 / 2 + 2 * Real.log (1 / a) + 2) +
        (Real.log (1 / a) + 1) / a ^ 3 +
        (1536 * (Real.log (1 / a) + 2)) / a ^ 3 =
        (Real.log (1 / a) ^ 2 + 1541 * Real.log (1 / a) + 3077) / a ^ 3 := by ring
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha0.le 3)
    linarith
  exact le_trans hcomb hfinal

private lemma S3fin_le_all (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (r : ℕ) :
    S3fin n (((2 * r + 1 : ℕ) : ℝ) * t) ≤
      (Real.log (1 / t) ^ 2 / 2 + 100 * (Real.log (1 / t) + 2)) /
        (((2 * r + 1 : ℕ) : ℝ) * t) ^ 2 := by
  set c : ℝ := ((2 * r + 1 : ℕ) : ℝ)
  have hc1 : 1 ≤ c := by dsimp only [c]; exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
  have ha0 : 0 < c * t := by positivity
  have hlogt0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  by_cases ha1 : c * t ≤ 1 / 2
  · have h := S3fin_le_small n ha0 ha1
    have hlog_le : Real.log (1 / (c * t)) ≤ Real.log (1 / t) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht0 (by nlinarith))
    have hlog_nn : 0 ≤ Real.log (1 / (c * t)) :=
      Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
    have hsq : Real.log (1 / (c * t)) ^ 2 ≤ Real.log (1 / t) ^ 2 := by nlinarith
    exact le_trans h (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  · push Not at ha1
    have h := S3fin_le_crude n ha0
    have h1 : 48 / (c * t) ^ 3 ≤ 96 / (c * t) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos ha0 3) (sq_pos_of_pos ha0)]
      nlinarith [sq_nonneg (c * t)]
    have h2 : 96 / (c * t) ^ 2 ≤ (Real.log (1 / t) ^ 2 / 2 + 100 * (Real.log (1 / t) + 2)) / (c * t) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log (1 / t))]) (sq_nonneg _)
    linarith

private lemma T3fin_le_all (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) (r : ℕ) :
    T3fin n (((2 * r + 1 : ℕ) : ℝ) * t) ≤
      (Real.log (1 / t) ^ 2 + 1600 * (Real.log (1 / t) + 2)) /
        (((2 * r + 1 : ℕ) : ℝ) * t) ^ 3 := by
  set c : ℝ := ((2 * r + 1 : ℕ) : ℝ)
  have hc1 : 1 ≤ c := by dsimp only [c]; exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
  have ha0 : 0 < c * t := by positivity
  have hlogt0 : 0 ≤ Real.log (1 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  by_cases ha1 : c * t ≤ 1 / 2
  · have h := T3fin_le_small n ha0 ha1
    have hlog_le : Real.log (1 / (c * t)) ≤ Real.log (1 / t) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le ht0 (by nlinarith))
    have hlog_nn : 0 ≤ Real.log (1 / (c * t)) :=
      Real.log_nonneg (by rw [le_div_iff₀ ha0]; linarith)
    have hsq : Real.log (1 / (c * t)) ^ 2 ≤ Real.log (1 / t) ^ 2 := by nlinarith
    exact le_trans h (div_le_div_of_nonneg_right (by linarith) (pow_nonneg ha0.le 3))
  · push Not at ha1
    have h := T3fin_le_crude n ha0
    have h1 : 192 / (c * t) ^ 4 ≤ 384 / (c * t) ^ 3 := by
      rw [div_le_div_iff₀ (pow_pos ha0 4) (pow_pos ha0 3)]
      have : 0 < (c * t) ^ 3 := pow_pos ha0 3
      nlinarith
    have h2 : 384 / (c * t) ^ 3 ≤ (Real.log (1 / t) ^ 2 + 1600 * (Real.log (1 / t) + 2)) / (c * t) ^ 3 :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (Real.log (1 / t))]) (pow_nonneg ha0.le 3)
    linarith

private lemma sq_ge_sub_two_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x - 1 ≤ y) :
    x ^ 2 - 2 * x ≤ y ^ 2 := by
  by_cases hx1 : x ≤ 1
  · nlinarith
  · push Not at hx1
    nlinarith

private lemma S3fin_ge (n : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (hn : 1 / a ^ 2 ≤ (n : ℝ)) :
    (Real.log (1 / a) ^ 2 / 2 - 27 * (Real.log (1 / a) + 1)) / a ^ 2 ≤ S3fin n a := by
  obtain ⟨hM2, _, hMle, hlog0, hlogle, hlogge⟩ := floor_inv_props ha0 ha1
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := by omega
  have hMn : M ≤ n := by
    have h1 : 1 / a ≤ 1 / a ^ 2 := by
      rw [div_le_div_iff₀ ha0 (sq_pos_of_pos ha0)]; nlinarith
    have : (M : ℝ) ≤ (n : ℝ) := le_trans hMle (le_trans h1 hn)
    exact_mod_cast this
  have hn1 : 1 ≤ n := by omega
  have hdrop : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i),
      ((i * j : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.exp (-(a * ((i * j : ℕ) : ℝ)) * (k : ℝ)) ≤
      S3fin n a := by
    unfold S3fin
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMn)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hdiv_le : M / i ≤ n := le_trans (Nat.div_le_self M i) hMn
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hdiv_le)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; rw [show -a * ((i : ℝ) * (j : ℝ) * (k : ℝ)) = -(a * ((i : ℝ) * (j : ℝ))) * (k : ℝ) by ring]; ring
  have hpt : ∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 (M / i),
      (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) - 1 / a -
        (6 / (a ^ 3 * (n : ℝ))) * ((1 / (i : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2)) ≤
      ((i * j : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.exp (-(a * ((i * j : ℕ) : ℝ)) * (k : ℝ)) := by
    intro i hi j hj
    rw [Finset.mem_Icc] at hi hj
    have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hijp : (0 : ℝ) < ((i * j : ℕ) : ℝ) := by push_cast; positivity
    set b := a * ((i * j : ℕ) : ℝ)
    have hb : 0 < b := mul_pos ha0 hijp
    have hb1 : b ≤ 1 := by
      have h1 : i * j ≤ M := le_trans (Nat.mul_le_mul_left i hj.2) (Nat.mul_div_le M i)
      have h2 : ((i * j : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      have h3 : ((i * j : ℕ) : ℝ) ≤ 1 / a := le_trans h2 hMle
      rw [le_div_iff₀ ha0] at h3
      dsimp only [b]; linarith
    have hk := sum_k_exp_ge_f1_sub n hn1 hb
    have hf := f1_ge_inv_sq_sub hb hb1
    have hcomb : 1 / b ^ 2 - 1 / b - 6 / (b ^ 3 * (n : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * Real.exp (-b * (k : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb hijp.le
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have heq : ((i * j : ℕ) : ℝ) * (1 / b ^ 2 - 1 / b - 6 / (b ^ 3 * (n : ℝ))) =
        (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) - 1 / a -
        (6 / (a ^ 3 * (n : ℝ))) * ((1 / (i : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2)) := by
      dsimp only [b]; push_cast; field_simp [ha0.ne', hip.ne', hjp.ne', hnp.ne']
    linarith
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
  simp_rw [Finset.sum_sub_distrib] at hsum
  have h1 : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i),
      (1 / a ^ 2) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) =
      (1 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have h2 : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i), (1 / a) ≤
      (Real.log (1 / a) + 1) / a ^ 2 := by
    have heq : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i), (1 / a) =
        (1 / a) * ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : M / i + 1 - 1 = M / i := Nat.add_sub_cancel _ 1
      rw [this]; ring
    rw [heq]
    have hcnt : ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ) ≤ (1 / a) * (Real.log (1 / a) + 1) := by
      calc ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ)
          ≤ ∑ i ∈ Finset.Icc 1 M, (M : ℝ) * (1 / (i : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_Icc] at hi
            have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [mul_one_div, le_div_iff₀ hip]
            exact_mod_cast Nat.div_mul_le_self M i
        _ = (M : ℝ) * ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) := by rw [Finset.mul_sum]
        _ ≤ (1 / a) * (Real.log (1 / a) + 1) := by
            have hH := harmonic_le_log_add_one M hM1
            have : ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ≤ Real.log (1 / a) + 1 := by linarith
            gcongr
    calc (1 / a) * ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ)
        ≤ (1 / a) * ((1 / a) * (Real.log (1 / a) + 1)) := mul_le_mul_of_nonneg_left hcnt (by positivity)
      _ = (Real.log (1 / a) + 1) / a ^ 2 := by ring
  have h3 : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i),
      (6 / (a ^ 3 * (n : ℝ))) * ((1 / (i : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2)) ≤ 24 / a ^ 2 := by
    have hle1 : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i),
        (6 / (a ^ 3 * (n : ℝ))) * ((1 / (i : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2)) ≤
        (6 / (a ^ 3 * (n : ℝ))) * ((∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2) *
          (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self M i))
        fun _ _ _ => by positivity
    have hsq := finset_sum_inv_sq_le M
    have h0 : 0 ≤ ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h4 : (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2) *
        (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 4 := by nlinarith
    have hna : 1 ≤ a ^ 2 * (n : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos ha0)] at hn; linarith
    have h5 : (6 / (a ^ 3 * (n : ℝ))) * 4 ≤ 24 / a ^ 2 := by
      have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [show (6 / (a ^ 3 * (n : ℝ))) * 4 = 24 / (a ^ 3 * (n : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos ha0)]
      have : a ≤ a ^ 3 * (n : ℝ) := by nlinarith
      nlinarith
    exact le_trans hle1 (le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) h5)
  have hH2 := (H2_bounds M hM1).1
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hsqM := sq_ge_sub_two_mul hlog0 hlogM0 hlogge
  have hmain : (Real.log (1 / a) ^ 2 / 2 - Real.log (1 / a) - 2) / a ^ 2 ≤
      (1 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) := by
    rw [show (Real.log (1 / a) ^ 2 / 2 - Real.log (1 / a) - 2) / a ^ 2 =
        (1 / a ^ 2) * (Real.log (1 / a) ^ 2 / 2 - Real.log (1 / a) - 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfinal : (Real.log (1 / a) ^ 2 / 2 - 27 * (Real.log (1 / a) + 1)) / a ^ 2 ≤
      (Real.log (1 / a) ^ 2 / 2 - Real.log (1 / a) - 2) / a ^ 2 - (Real.log (1 / a) + 1) / a ^ 2 - 24 / a ^ 2 := by
    have : (Real.log (1 / a) ^ 2 / 2 - Real.log (1 / a) - 2) / a ^ 2 - (Real.log (1 / a) + 1) / a ^ 2 - 24 / a ^ 2 =
        (Real.log (1 / a) ^ 2 / 2 - 2 * Real.log (1 / a) - 27) / a ^ 2 := by ring
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg a)
    linarith
  linarith

private lemma T3fin_ge (n : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) (hn : 1 / a ^ 2 ≤ (n : ℝ)) :
    (Real.log (1 / a) ^ 2 - 105 * (Real.log (1 / a) + 1)) / a ^ 3 ≤ T3fin n a := by
  obtain ⟨hM2, _, hMle, hlog0, hlogle, hlogge⟩ := floor_inv_props ha0 ha1
  set M := Nat.floor (1 / a)
  have hM1 : 1 ≤ M := by omega
  have hMn : M ≤ n := by
    have h1 : 1 / a ≤ 1 / a ^ 2 := by
      rw [div_le_div_iff₀ ha0 (sq_pos_of_pos ha0)]; nlinarith
    have : (M : ℝ) ≤ (n : ℝ) := le_trans hMle (le_trans h1 hn)
    exact_mod_cast this
  have hn1 : 1 ≤ n := by omega
  have hdrop : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i),
      ((i * j : ℕ) : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * Real.exp (-(a * ((i * j : ℕ) : ℝ)) * (k : ℝ)) ≤
      T3fin n a := by
    unfold T3fin
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hMn)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    have hdiv_le : M / i ≤ n := le_trans (Nat.div_le_self M i) hMn
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hdiv_le)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; rw [show -a * ((i : ℝ) * (j : ℝ) * (k : ℝ)) = -(a * ((i : ℝ) * (j : ℝ))) * (k : ℝ) by ring]; ring
  have hpt : ∀ i ∈ Finset.Icc 1 M, ∀ j ∈ Finset.Icc 1 (M / i),
      (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) - 3 / a ^ 2 -
        (24 / (a ^ 4 * (n : ℝ))) * ((1 / (i : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2)) ≤
      ((i * j : ℕ) : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * Real.exp (-(a * ((i * j : ℕ) : ℝ)) * (k : ℝ)) := by
    intro i hi j hj
    rw [Finset.mem_Icc] at hi hj
    have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
    have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hijp : (0 : ℝ) < ((i * j : ℕ) : ℝ) := by push_cast; positivity
    set b := a * ((i * j : ℕ) : ℝ)
    have hb : 0 < b := mul_pos ha0 hijp
    have hb1 : b ≤ 1 := by
      have h1 : i * j ≤ M := le_trans (Nat.mul_le_mul_left i hj.2) (Nat.mul_div_le M i)
      have h2 : ((i * j : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      have h3 : ((i * j : ℕ) : ℝ) ≤ 1 / a := le_trans h2 hMle
      rw [le_div_iff₀ ha0] at h3
      dsimp only [b]; linarith
    have hk := sum_k_sq_exp_ge_f2_sub n hn1 hb
    have hf := f2_ge_two_inv_cube_sub hb hb1
    have hcomb : 2 / b ^ 3 - 3 / b ^ 2 - 24 / (b ^ 4 * (n : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * Real.exp (-b * (k : ℝ)) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg ((i * j : ℕ) : ℝ))
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have heq : ((i * j : ℕ) : ℝ) ^ 2 * (2 / b ^ 3 - 3 / b ^ 2 - 24 / (b ^ 4 * (n : ℝ))) =
        (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) - 3 / a ^ 2 -
        (24 / (a ^ 4 * (n : ℝ))) * ((1 / (i : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2)) := by
      dsimp only [b]; push_cast; field_simp [ha0.ne', hip.ne', hjp.ne', hnp.ne']
    linarith
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpt i hi j hj
  simp_rw [Finset.sum_sub_distrib] at hsum
  have h1 : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i),
      (2 / a ^ 3) * ((1 / (i : ℝ)) * (1 / (j : ℝ))) =
      (2 / a ^ 3) * ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have h2 : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i), (3 / a ^ 2) ≤
      3 * (Real.log (1 / a) + 1) / a ^ 3 := by
    have heq : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i), (3 / a ^ 2) =
        (3 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have : M / i + 1 - 1 = M / i := Nat.add_sub_cancel _ 1
      rw [this]; ring
    rw [heq]
    have hcnt : ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ) ≤ (1 / a) * (Real.log (1 / a) + 1) := by
      calc ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ)
          ≤ ∑ i ∈ Finset.Icc 1 M, (M : ℝ) * (1 / (i : ℝ)) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [Finset.mem_Icc] at hi
            have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
            rw [mul_one_div, le_div_iff₀ hip]
            exact_mod_cast Nat.div_mul_le_self M i
        _ = (M : ℝ) * ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) := by rw [Finset.mul_sum]
        _ ≤ (1 / a) * (Real.log (1 / a) + 1) := by
            have hH := harmonic_le_log_add_one M hM1
            have : ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ≤ Real.log (1 / a) + 1 := by linarith
            gcongr
    calc (3 / a ^ 2) * ∑ i ∈ Finset.Icc 1 M, ((M / i : ℕ) : ℝ)
        ≤ (3 / a ^ 2) * ((1 / a) * (Real.log (1 / a) + 1)) := mul_le_mul_of_nonneg_left hcnt (by positivity)
      _ = 3 * (Real.log (1 / a) + 1) / a ^ 3 := by ring
  have h3 : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i),
      (24 / (a ^ 4 * (n : ℝ))) * ((1 / (i : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2)) ≤ 96 / a ^ 3 := by
    have hle1 : ∑ i ∈ Finset.Icc 1 M, ∑ j ∈ Finset.Icc 1 (M / i),
        (24 / (a ^ 4 * (n : ℝ))) * ((1 / (i : ℝ) ^ 2) * (1 / (j : ℝ) ^ 2)) ≤
        (24 / (a ^ 4 * (n : ℝ))) * ((∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2) *
          (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2)) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self M i))
        fun _ _ _ => by positivity
    have hsq := finset_sum_inv_sq_le M
    have h0 : 0 ≤ ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h4 : (∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2) *
        (∑ j ∈ Finset.Icc 1 M, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 4 := by nlinarith
    have hna : 1 ≤ a ^ 2 * (n : ℝ) := by
      rw [div_le_iff₀ (sq_pos_of_pos ha0)] at hn; linarith
    have h5 : (24 / (a ^ 4 * (n : ℝ))) * 4 ≤ 96 / a ^ 3 := by
      have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [show (24 / (a ^ 4 * (n : ℝ))) * 4 = 96 / (a ^ 4 * (n : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (pow_pos ha0 3)]
      have hpow : a ^ 3 ≤ a ^ 4 * (n : ℝ) := by
        have : a ≤ a ^ 2 * (n : ℝ) := by linarith
        have : a ^ 3 ≤ a ^ 3 * (a * (n : ℝ)) := by
          have : 1 ≤ a * (n : ℝ) := by nlinarith
          nlinarith [pow_pos ha0 3]
        nlinarith
      nlinarith
    exact le_trans hle1 (le_trans (mul_le_mul_of_nonneg_left h4 (by positivity)) h5)
  have hH2 := (H2_bounds M hM1).1
  have hlogM0 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hsqM := sq_ge_sub_two_mul hlog0 hlogM0 hlogge
  have hmain : (Real.log (1 / a) ^ 2 - 2 * Real.log (1 / a) - 4) / a ^ 3 ≤
      (2 / a ^ 3) * ∑ i ∈ Finset.Icc 1 M, (1 / (i : ℝ)) * ∑ j ∈ Finset.Icc 1 (M / i), (1 / (j : ℝ)) := by
    rw [show (Real.log (1 / a) ^ 2 - 2 * Real.log (1 / a) - 4) / a ^ 3 =
        (2 / a ^ 3) * (Real.log (1 / a) ^ 2 / 2 - Real.log (1 / a) - 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfinal : (Real.log (1 / a) ^ 2 - 105 * (Real.log (1 / a) + 1)) / a ^ 3 ≤
      (Real.log (1 / a) ^ 2 - 2 * Real.log (1 / a) - 4) / a ^ 3 - 3 * (Real.log (1 / a) + 1) / a ^ 3 - 96 / a ^ 3 := by
    have : (Real.log (1 / a) ^ 2 - 2 * Real.log (1 / a) - 4) / a ^ 3 - 3 * (Real.log (1 / a) + 1) / a ^ 3 - 96 / a ^ 3 =
        (Real.log (1 / a) ^ 2 - 5 * Real.log (1 / a) - 103) / a ^ 3 := by ring
    rw [this]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg ha0.le 3)
    linarith
  linarith

/-! ### Section 4: `Fn`, `μn`, `Vn` and connection to `OMA.S_oeis_a318764.a` -/

private noncomputable def Fn (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
    ((i * j * k : ℕ) : ℝ) *
      Real.log ((1 + Real.exp (-t * ((i * j * k : ℕ) : ℝ))) /
        (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ))))

private noncomputable def μn (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
    2 * ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-t * ((i * j * k : ℕ) : ℝ)) /
      (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ)) ^ 2)

private noncomputable def Vn (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
    ((i * j * k : ℕ) : ℝ) *
      (2 * ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-t * ((i * j * k : ℕ) : ℝ)) /
        (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ))) ^ 2 -
      (2 * ((i * j * k : ℕ) : ℝ) * Real.exp (-t * ((i * j * k : ℕ) : ℝ)) /
        (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ)) ^ 2)) ^ 2)

private lemma hasSum_Fn (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun r : ℕ => (2 / ((2 * r + 1 : ℕ) : ℝ)) * S3fin n (((2 * r + 1 : ℕ) : ℝ) * t))
      (Fn n t) := by
  unfold Fn
  have hterm : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n,
      HasSum (fun r : ℕ => (2 / ((2 * r + 1 : ℕ) : ℝ)) *
        (((i * j * k : ℕ) : ℝ) * Real.exp (-(((2 * r + 1 : ℕ) : ℝ) * t) * ((i * j * k : ℕ) : ℝ))))
      (((i * j * k : ℕ) : ℝ) *
        Real.log ((1 + Real.exp (-t * ((i * j * k : ℕ) : ℝ))) /
          (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ))))) := by
    intro i hi j hj k hk
    rw [Finset.mem_Icc] at hi hj hk
    have hm : (0 : ℝ) < ((i * j * k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hu0 : 0 ≤ Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := (Real.exp_pos _).le
    have hu1 : Real.exp (-t * ((i * j * k : ℕ) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have h := (hasSum_log_one_add_div_one_sub hu0 hu1).mul_left ((i * j * k : ℕ) : ℝ)
    refine h.congr_fun fun r => ?_
    rw [← Real.exp_nat_mul]
    have hexp : ((2 * r + 1 : ℕ) : ℝ) * (-t * ((i * j * k : ℕ) : ℝ)) =
        -(((2 * r + 1 : ℕ) : ℝ) * t) * ((i * j * k : ℕ) : ℝ) := by ring
    rw [hexp]; ring
  have hsum := hasSum_sum fun i hi => hasSum_sum fun j hj => hasSum_sum fun k hk => hterm i hi j hj k hk
  refine hsum.congr_fun fun r => ?_
  unfold S3fin
  simp_rw [Finset.mul_sum]

private lemma hasSum_μn (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun r : ℕ => 2 * T3fin n (((2 * r + 1 : ℕ) : ℝ) * t)) (μn n t) := by
  unfold μn
  have hterm : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n, ∀ k ∈ Finset.Icc 1 n,
      HasSum (fun r : ℕ => 2 *
        (((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-(((2 * r + 1 : ℕ) : ℝ) * t) * ((i * j * k : ℕ) : ℝ))))
      (2 * ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-t * ((i * j * k : ℕ) : ℝ)) /
        (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ)) ^ 2)) := by
    intro i hi j hj k hk
    rw [Finset.mem_Icc] at hi hj hk
    have hm : (0 : ℝ) < ((i * j * k : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
    have hu0 : 0 ≤ Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := (Real.exp_pos _).le
    have hu1 : Real.exp (-t * ((i * j * k : ℕ) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith)
    have h := (hasSum_two_u_div_one_sub_sq hu0 hu1).mul_left (((i * j * k : ℕ) : ℝ) ^ 2)
    have hval : ((i * j * k : ℕ) : ℝ) ^ 2 *
        (2 * Real.exp (-t * ((i * j * k : ℕ) : ℝ)) / (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ)) ^ 2)) =
        2 * ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-t * ((i * j * k : ℕ) : ℝ)) /
          (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ)) ^ 2) := by ring
    rw [hval] at h
    refine h.congr_fun fun r => ?_
    rw [← Real.exp_nat_mul]
    have hexp : ((2 * r + 1 : ℕ) : ℝ) * (-t * ((i * j * k : ℕ) : ℝ)) =
        -(((2 * r + 1 : ℕ) : ℝ) * t) * ((i * j * k : ℕ) : ℝ) := by ring
    rw [hexp]; ring
  have hsum := hasSum_sum fun i hi => hasSum_sum fun j hj => hasSum_sum fun k hk => hterm i hi j hj k hk
  refine hsum.congr_fun fun r => ?_
  unfold T3fin
  simp_rw [Finset.mul_sum]

private lemma Fn_le (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    Fn n t ≤ (7 / 8 : ℝ) * (riemannZeta 3).re *
      (Real.log (1 / t) ^ 2 + 200 * (Real.log (1 / t) + 2)) / t ^ 2 := by
  have hs := hasSum_Fn n ht0
  have hsumm_odd : Summable fun r : ℕ => (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective (fun a b hab => by omega)
  set C := (Real.log (1 / t) ^ 2 + 200 * (Real.log (1 / t) + 2)) / t ^ 2
  have hpt : ∀ r : ℕ, (2 / ((2 * r + 1 : ℕ) : ℝ)) * S3fin n (((2 * r + 1 : ℕ) : ℝ) * t) ≤
      C * ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) := by
    intro r
    have hS := S3fin_le_all n ht0 ht1 r
    have hc : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
    calc (2 / ((2 * r + 1 : ℕ) : ℝ)) * S3fin n (((2 * r + 1 : ℕ) : ℝ) * t)
        ≤ (2 / ((2 * r + 1 : ℕ) : ℝ)) *
            ((Real.log (1 / t) ^ 2 / 2 + 100 * (Real.log (1 / t) + 2)) /
              (((2 * r + 1 : ℕ) : ℝ) * t) ^ 2) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ = C * ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) := by
          dsimp only [C]; field_simp [hc.ne', ht0.ne']; ring
  rw [← hs.tsum_eq]
  calc ∑' r : ℕ, (2 / ((2 * r + 1 : ℕ) : ℝ)) * S3fin n (((2 * r + 1 : ℕ) : ℝ) * t)
      ≤ ∑' r : ℕ, C * ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) :=
        hs.summable.tsum_le_tsum hpt (hsumm_odd.mul_left C)
    _ = C * ∑' r : ℕ, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 := tsum_mul_left
    _ = (7 / 8 : ℝ) * (riemannZeta 3).re *
          (Real.log (1 / t) ^ 2 + 200 * (Real.log (1 / t) + 2)) / t ^ 2 := by
        rw [tsum_odd_inv_cube]; dsimp only [C]; ring

private lemma μn_le (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    μn n t ≤ (7 / 4 : ℝ) * (riemannZeta 3).re *
      (Real.log (1 / t) ^ 2 + 1600 * (Real.log (1 / t) + 2)) / t ^ 3 := by
  have hs := hasSum_μn n ht0
  have hsumm_odd : Summable fun r : ℕ => (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective (fun a b hab => by omega)
  set C := 2 * (Real.log (1 / t) ^ 2 + 1600 * (Real.log (1 / t) + 2)) / t ^ 3
  have hpt : ∀ r : ℕ, 2 * T3fin n (((2 * r + 1 : ℕ) : ℝ) * t) ≤
      C * ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) := by
    intro r
    have hT := T3fin_le_all n ht0 ht1 r
    have hc : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
    calc 2 * T3fin n (((2 * r + 1 : ℕ) : ℝ) * t)
        ≤ 2 * ((Real.log (1 / t) ^ 2 + 1600 * (Real.log (1 / t) + 2)) /
            (((2 * r + 1 : ℕ) : ℝ) * t) ^ 3) := mul_le_mul_of_nonneg_left hT (by norm_num)
      _ = C * ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) := by
          dsimp only [C]; field_simp [hc.ne', ht0.ne']
  rw [← hs.tsum_eq]
  calc ∑' r : ℕ, 2 * T3fin n (((2 * r + 1 : ℕ) : ℝ) * t)
      ≤ ∑' r : ℕ, C * ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) :=
        hs.summable.tsum_le_tsum hpt (hsumm_odd.mul_left C)
    _ = C * ∑' r : ℕ, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 := tsum_mul_left
    _ = (7 / 4 : ℝ) * (riemannZeta 3).re *
          (Real.log (1 / t) ^ 2 + 1600 * (Real.log (1 / t) + 2)) / t ^ 3 := by
        rw [tsum_odd_inv_cube]; dsimp only [C]; ring

private lemma Fn_ge (n R : ℕ) {t : ℝ} (ht0 : 0 < t)
    (htR : ((2 * R + 1 : ℕ) : ℝ) * t ≤ 1 / 2) (hn : 1 / t ^ 2 ≤ (n : ℝ)) :
    (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) *
      (Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54) * (Real.log (1 / t) + 1)) / t ^ 2 ≤
      Fn n t := by
  have hs := hasSum_Fn n ht0
  have hlogt0 : 0 ≤ Real.log (1 / t) := by
    have : t ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * R + 1)
      nlinarith
    exact Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  have hnn : ∀ r : ℕ, 0 ≤ (2 / ((2 * r + 1 : ℕ) : ℝ)) * S3fin n (((2 * r + 1 : ℕ) : ℝ) * t) := fun r =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity)
  have hsum_le : ∑ r ∈ Finset.range R,
      (2 / ((2 * r + 1 : ℕ) : ℝ)) * S3fin n (((2 * r + 1 : ℕ) : ℝ) * t) ≤ Fn n t := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range R) fun r _ => hnn r
  have hpt : ∀ r ∈ Finset.range R,
      ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) *
        ((Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54) * (Real.log (1 / t) + 1)) / t ^ 2) ≤
      (2 / ((2 * r + 1 : ℕ) : ℝ)) * S3fin n (((2 * r + 1 : ℕ) : ℝ) * t) := by
    intro r hr
    rw [Finset.mem_range] at hr
    set c : ℝ := ((2 * r + 1 : ℕ) : ℝ)
    have hc1 : 1 ≤ c := by dsimp only [c]; exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
    have hcR : c ≤ ((2 * R + 1 : ℕ) : ℝ) := by dsimp only [c]; exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * R + 1)
    have ha0 : 0 < c * t := by positivity
    have ha1 : c * t ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right hcR ht0.le) htR
    have hna : 1 / (c * t) ^ 2 ≤ (n : ℝ) := by
      have hct : t ≤ c * t := by nlinarith
      have : 1 / (c * t) ^ 2 ≤ 1 / t ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos ht0) (by nlinarith)
      linarith
    have hS := S3fin_ge n ha0 ha1 hna
    have hloga : Real.log (1 / (c * t)) = Real.log (1 / t) - Real.log c := by
      rw [show 1 / (c * t) = (1 / t) / c by ring, Real.log_div (by positivity) (by positivity)]
    have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc1
    have hlogc_le : Real.log c ≤ Real.log ((2 * R + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hcR
    have hsq : Real.log (1 / t) ^ 2 - 2 * Real.log ((2 * R + 1 : ℕ) : ℝ) * Real.log (1 / t) ≤
        Real.log (1 / (c * t)) ^ 2 := by
      rw [hloga]
      nlinarith [sq_nonneg (Real.log c)]
    have hnum : (Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54) * (Real.log (1 / t) + 1)) / 2 ≤
        Real.log (1 / (c * t)) ^ 2 / 2 - 27 * (Real.log (1 / (c * t)) + 1) := by
      have : Real.log (1 / (c * t)) ≤ Real.log (1 / t) := by linarith
      have : 0 ≤ Real.log ((2 * R + 1 : ℕ) : ℝ) := le_trans hlogc_nn hlogc_le
      nlinarith
    calc ((1 : ℝ) / c ^ 3) *
          ((Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54) * (Real.log (1 / t) + 1)) / t ^ 2)
        = (2 / c) * (((Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54) * (Real.log (1 / t) + 1)) / 2) / (c * t) ^ 2) := by
          field_simp [(by linarith : c ≠ 0), ht0.ne']
      _ ≤ (2 / c) * ((Real.log (1 / (c * t)) ^ 2 / 2 - 27 * (Real.log (1 / (c * t)) + 1)) / (c * t) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (sq_nonneg _)) (by positivity)
      _ ≤ (2 / c) * S3fin n (c * t) := mul_le_mul_of_nonneg_left hS (by positivity)
  have htot := Finset.sum_le_sum hpt
  rw [← Finset.sum_mul] at htot
  have heq : (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) *
      ((Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54) * (Real.log (1 / t) + 1)) / t ^ 2) =
      (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) *
      (Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54) * (Real.log (1 / t) + 1)) / t ^ 2 := by ring
  linarith

private lemma μn_ge (n R : ℕ) {t : ℝ} (ht0 : 0 < t)
    (htR : ((2 * R + 1 : ℕ) : ℝ) * t ≤ 1 / 2) (hn : 1 / t ^ 2 ≤ (n : ℝ)) :
    2 * (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) *
      (Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105) * (Real.log (1 / t) + 1)) / t ^ 3 ≤
      μn n t := by
  have hs := hasSum_μn n ht0
  have hlogt0 : 0 ≤ Real.log (1 / t) := by
    have : t ≤ 1 / 2 := by
      have h1 : (1 : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * R + 1)
      nlinarith
    exact Real.log_nonneg (by rw [le_div_iff₀ ht0]; linarith)
  have hnn : ∀ r : ℕ, 0 ≤ 2 * T3fin n (((2 * r + 1 : ℕ) : ℝ) * t) := fun r =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity)
  have hsum_le : ∑ r ∈ Finset.range R, 2 * T3fin n (((2 * r + 1 : ℕ) : ℝ) * t) ≤ μn n t := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum (Finset.range R) fun r _ => hnn r
  have hpt : ∀ r ∈ Finset.range R,
      ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) *
        (2 * (Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105) * (Real.log (1 / t) + 1)) / t ^ 3) ≤
      2 * T3fin n (((2 * r + 1 : ℕ) : ℝ) * t) := by
    intro r hr
    rw [Finset.mem_range] at hr
    set c : ℝ := ((2 * r + 1 : ℕ) : ℝ)
    have hc1 : 1 ≤ c := by dsimp only [c]; exact_mod_cast (by omega : 1 ≤ 2 * r + 1)
    have hcR : c ≤ ((2 * R + 1 : ℕ) : ℝ) := by dsimp only [c]; exact_mod_cast (by omega : 2 * r + 1 ≤ 2 * R + 1)
    have ha0 : 0 < c * t := by positivity
    have ha1 : c * t ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_right hcR ht0.le) htR
    have hna : 1 / (c * t) ^ 2 ≤ (n : ℝ) := by
      have hct : t ≤ c * t := by nlinarith
      have : 1 / (c * t) ^ 2 ≤ 1 / t ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos ht0) (by nlinarith)
      linarith
    have hT := T3fin_ge n ha0 ha1 hna
    have hloga : Real.log (1 / (c * t)) = Real.log (1 / t) - Real.log c := by
      rw [show 1 / (c * t) = (1 / t) / c by ring, Real.log_div (by positivity) (by positivity)]
    have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc1
    have hlogc_le : Real.log c ≤ Real.log ((2 * R + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hcR
    have hsq : Real.log (1 / t) ^ 2 - 2 * Real.log ((2 * R + 1 : ℕ) : ℝ) * Real.log (1 / t) ≤
        Real.log (1 / (c * t)) ^ 2 := by
      rw [hloga]
      nlinarith [sq_nonneg (Real.log c)]
    have hnum : Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105) * (Real.log (1 / t) + 1) ≤
        Real.log (1 / (c * t)) ^ 2 - 105 * (Real.log (1 / (c * t)) + 1) := by
      have : Real.log (1 / (c * t)) ≤ Real.log (1 / t) := by linarith
      have : 0 ≤ Real.log ((2 * R + 1 : ℕ) : ℝ) := le_trans hlogc_nn hlogc_le
      nlinarith
    calc ((1 : ℝ) / c ^ 3) *
          (2 * (Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105) * (Real.log (1 / t) + 1)) / t ^ 3)
        = 2 * ((Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105) * (Real.log (1 / t) + 1)) / (c * t) ^ 3) := by
          field_simp [(by linarith : c ≠ 0), ht0.ne']
      _ ≤ 2 * ((Real.log (1 / (c * t)) ^ 2 - 105 * (Real.log (1 / (c * t)) + 1)) / (c * t) ^ 3) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum (pow_nonneg ha0.le 3)) (by norm_num)
      _ ≤ 2 * T3fin n (c * t) := mul_le_mul_of_nonneg_left hT (by norm_num)
  have htot := Finset.sum_le_sum hpt
  rw [← Finset.sum_mul] at htot
  have heq : (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) *
      (2 * (Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105) * (Real.log (1 / t) + 1)) / t ^ 3) =
      2 * (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3) *
      (Real.log (1 / t) ^ 2 - (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105) * (Real.log (1 / t) + 1)) / t ^ 3 := by ring
  linarith

private lemma Vn_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Vn n t ≤ 7680 / t ^ 5 := by
  unfold Vn
  calc ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        ((i * j * k : ℕ) : ℝ) *
          (2 * ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-t * ((i * j * k : ℕ) : ℝ)) /
            (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ))) ^ 2 -
          (2 * ((i * j * k : ℕ) : ℝ) * Real.exp (-t * ((i * j * k : ℕ) : ℝ)) /
            (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ)) ^ 2)) ^ 2)
      ≤ ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
        (960 / t ^ 5) * ((1 / (i : ℝ) ^ 2) * ((1 / (j : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2))) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Icc] at hi hj hk
          have hip : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
          have hjp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          have hkp : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          set m : ℝ := ((i * j * k : ℕ) : ℝ)
          have hm : 0 < m := by dsimp only [m]; push_cast; positivity
          have hf := f1_le_480_div_pow5 (mul_pos ht hm)
          have hneg : -t * m = -(t * m) := by ring
          have hsq : 0 ≤ (2 * m * Real.exp (-(t * m)) / (1 - Real.exp (-(t * m)) ^ 2)) ^ 2 := sq_nonneg _
          rw [hneg]
          calc m * (2 * m ^ 2 * Real.exp (-(t * m)) / (1 - Real.exp (-(t * m))) ^ 2 -
                (2 * m * Real.exp (-(t * m)) / (1 - Real.exp (-(t * m)) ^ 2)) ^ 2)
              ≤ m * (2 * m ^ 2 * (Real.exp (-(t * m)) / (1 - Real.exp (-(t * m))) ^ 2)) := by
                refine mul_le_mul_of_nonneg_left ?_ hm.le
                have : 2 * m ^ 2 * Real.exp (-(t * m)) / (1 - Real.exp (-(t * m))) ^ 2 =
                    2 * m ^ 2 * (Real.exp (-(t * m)) / (1 - Real.exp (-(t * m))) ^ 2) := by ring
                linarith
            _ ≤ m * (2 * m ^ 2 * (480 / (t * m) ^ 5)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by positivity)) hm.le
            _ = (960 / t ^ 5) * ((1 / (i : ℝ) ^ 2) * ((1 / (j : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2))) := by
                dsimp only [m]; push_cast; field_simp [ht.ne', hip.ne', hjp.ne', hkp.ne']; ring
    _ = (960 / t ^ 5) * (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
          (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) *
          (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ (960 / t ^ 5) * 2 * 2 * 2 := by
          have h := finset_sum_inv_sq_le n
          have h0 : 0 ≤ ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2 :=
            Finset.sum_nonneg fun _ _ => by positivity
          have h1 : (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
              (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) ≤ 2 * 2 := by nlinarith
          have h2 : (∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / (i : ℝ) ^ 2) *
              (∑ j ∈ Finset.Icc 1 n, (1 : ℝ) / (j : ℝ) ^ 2) *
              (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ^ 2) ≤ 2 * 2 * 2 := by nlinarith
          have hpos : 0 ≤ 960 / t ^ 5 := by positivity
          nlinarith
    _ = 7680 / t ^ 5 := by ring

/-! ### Section 4b: Connecting `OMA.S_oeis_a318764.a` to `Fn`, `μn`, `Vn` -/

private noncomputable def Pn (n : ℕ) : PowerSeries ℚ :=
  ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 n, ∏ k ∈ Finset.Icc 1 n,
    (F (i * j * k)) ^ (i * j * k)

private lemma a_eq_coeff_Pn (n : ℕ) :
    OMA.S_oeis_a318764.a n = PowerSeries.coeff n (Pn n) := rfl

private lemma hasMom_Pn (n : ℕ) {t : ℝ} (ht : 0 < t) :
    HasMom (Pn n) (Real.exp (-t)) (Real.exp (Fn n t)) (μn n t) (Vn n t) := by
  have hx0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hx1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have h1 := HasMom.prod (Finset.Icc 1 n) hx0.le fun i hi =>
    HasMom.prod (Finset.Icc 1 n) hx0.le fun j hj =>
      HasMom.prod (Finset.Icc 1 n) hx0.le fun k hk => by
        rw [Finset.mem_Icc] at hi hj hk
        have hm : 1 ≤ i * j * k := by
          have : 1 ≤ i * j := Nat.mul_pos (by omega) (by omega)
          exact Nat.mul_pos this (by omega)
        exact (HasMom.F_m hm hx0 hx1).pow hx0.le (i * j * k)
  have hZ : (∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 n, ∏ k ∈ Finset.Icc 1 n,
      ((1 + Real.exp (-t) ^ (i * j * k)) / (1 - Real.exp (-t) ^ (i * j * k))) ^ (i * j * k)) =
      Real.exp (Fn n t) := by
    unfold Fn
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hi hj hk
    have hpow : Real.exp (-t) ^ (i * j * k) = Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
    have hu1 : Real.exp (-t * ((i * j * k : ℕ) : ℝ)) < 1 :=
      Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < ((i * j * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)); nlinarith)
    have hpos : 0 < (1 + Real.exp (-t * ((i * j * k : ℕ) : ℝ))) /
        (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ))) :=
      div_pos (by linarith [Real.exp_pos (-t * ((i * j * k : ℕ) : ℝ))]) (sub_pos.mpr hu1)
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  have hμ : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
      ((i * j * k : ℕ) : ℝ) * (2 * ((i * j * k : ℕ) : ℝ) * Real.exp (-t) ^ (i * j * k) /
        (1 - (Real.exp (-t) ^ (i * j * k)) ^ 2))) = μn n t := by
    unfold μn
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hpow : Real.exp (-t) ^ (i * j * k) = Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]; ring
  have hV : (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
      ((i * j * k : ℕ) : ℝ) *
        (2 * ((i * j * k : ℕ) : ℝ) ^ 2 * Real.exp (-t) ^ (i * j * k) /
          (1 - Real.exp (-t) ^ (i * j * k)) ^ 2 -
        (2 * ((i * j * k : ℕ) : ℝ) * Real.exp (-t) ^ (i * j * k) /
          (1 - (Real.exp (-t) ^ (i * j * k)) ^ 2)) ^ 2)) = Vn n t := by
    unfold Vn
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hpow : Real.exp (-t) ^ (i * j * k) = Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow]
  rw [hZ, hμ, hV] at h1
  exact h1

private lemma log_a_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log ((OMA.S_oeis_a318764.a n : ℚ) : ℝ) ≤ (n : ℝ) * t + Fn n t := by
  have hm := hasMom_Pn n ht
  have hterm : coeffR n (Pn n) * Real.exp (-t) ^ n ≤ Real.exp (Fn n t) := by
    rw [← hm.sum0.tsum_eq]
    exact hm.sum0.summable.le_tsum n fun k _ =>
      mul_nonneg (coeffR_nonneg hm.nonneg k) (pow_nonneg (Real.exp_pos _).le k)
  have hpow : Real.exp (-t) ^ n = Real.exp (-((n : ℝ) * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hpow] at hterm
  have ha_le : coeffR n (Pn n) ≤ Real.exp ((n : ℝ) * t + Fn n t) := by
    rw [Real.exp_add]
    have h1 := mul_le_mul_of_nonneg_right hterm (Real.exp_pos ((n : ℝ) * t)).le
    have h2 : Real.exp (-((n : ℝ) * t)) * Real.exp ((n : ℝ) * t) = 1 := by
      rw [← Real.exp_add]; simp
    linarith [show coeffR n (Pn n) * Real.exp (-((n : ℝ) * t)) * Real.exp ((n : ℝ) * t) = coeffR n (Pn n) by
      rw [mul_assoc, h2, mul_one]]
  by_cases hpos : 0 < coeffR n (Pn n)
  · have hlog := Real.log_le_log hpos ha_le
    rw [Real.log_exp] at hlog
    exact hlog
  · have h0 : coeffR n (Pn n) = 0 := le_antisymm (not_lt.mp hpos) (coeffR_nonneg hm.nonneg n)
    change Real.log (coeffR n (Pn n)) ≤ (n : ℝ) * t + Fn n t
    rw [h0, Real.log_zero]
    have hFn : 0 ≤ Fn n t := by
      unfold Fn
      refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun k hk => ?_
      rw [Finset.mem_Icc] at hi hj hk
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      have hu0 : 0 < Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := Real.exp_pos _
      have hu1 : Real.exp (-t * ((i * j * k : ℕ) : ℝ)) < 1 :=
        Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < ((i * j * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)); nlinarith)
      rw [one_le_div (sub_pos.mpr hu1)]; linarith
    positivity

private lemma Pn_split {n : ℕ} (hn : 1 ≤ n) :
    ∃ R : PowerSeries ℚ, Pn n = F 1 * R ∧
      ∀ {t : ℝ}, 0 < t →
        HasMom R (Real.exp (-t))
          (Real.exp (Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t)))))
          (μn n t - 2 * Real.exp (-t) / (1 - Real.exp (-t) ^ 2))
          (Vn n t - (2 * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
            (2 * Real.exp (-t) / (1 - Real.exp (-t) ^ 2)) ^ 2)) := by
  let S : Finset (ℕ × ℕ × ℕ) := (Finset.Icc 1 n) ×ˢ ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n))
  have h1mem : (1, 1, 1) ∈ S := by simp [S, hn]
  let R : PowerSeries ℚ := ∏ p ∈ S.erase (1, 1, 1), (F (p.1 * p.2.1 * p.2.2)) ^ (p.1 * p.2.1 * p.2.2)
  refine ⟨R, ?_, ?_⟩
  · have hPn : Pn n = ∏ p ∈ S, (F (p.1 * p.2.1 * p.2.2)) ^ (p.1 * p.2.1 * p.2.2) := by
      unfold Pn; simp only [S, Finset.prod_product]
    rw [hPn, ← Finset.mul_prod_erase S _ h1mem]
    simp [R]
  · intro t ht
    have hx0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hx1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have hR := HasMom.prod (S.erase (1, 1, 1)) hx0.le fun p hp => by
      have hpS := Finset.mem_of_mem_erase hp
      simp only [S, Finset.mem_product, Finset.mem_Icc] at hpS
      have hm : 1 ≤ p.1 * p.2.1 * p.2.2 := by
        have : 1 ≤ p.1 * p.2.1 := Nat.mul_pos (by omega) (by omega)
        exact Nat.mul_pos this (by omega)
      exact (HasMom.F_m hm hx0 hx1).pow hx0.le (p.1 * p.2.1 * p.2.2)
    have hZ : (∏ p ∈ S.erase (1, 1, 1),
        ((1 + Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2)) / (1 - Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2))) ^
          (p.1 * p.2.1 * p.2.2)) =
        Real.exp (Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t)))) := by
      have htot : (∏ p ∈ S,
          ((1 + Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2)) / (1 - Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2))) ^
            (p.1 * p.2.1 * p.2.2)) = Real.exp (Fn n t) := by
        simp only [S, Finset.prod_product]
        unfold Fn
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun k hk => ?_
        rw [Finset.mem_Icc] at hi hj hk
        have hpow : Real.exp (-t) ^ (i * j * k) = Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow]
        have hu1 : Real.exp (-t * ((i * j * k : ℕ) : ℝ)) < 1 :=
          Real.exp_lt_one_iff.mpr (by have : (0 : ℝ) < ((i * j * k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)); nlinarith)
        have hpos : 0 < (1 + Real.exp (-t * ((i * j * k : ℕ) : ℝ))) /
            (1 - Real.exp (-t * ((i * j * k : ℕ) : ℝ))) :=
          div_pos (by linarith [Real.exp_pos (-t * ((i * j * k : ℕ) : ℝ))]) (sub_pos.mpr hu1)
        rw [Real.exp_nat_mul, Real.exp_log hpos]
      rw [← Finset.mul_prod_erase S _ h1mem] at htot
      simp only [mul_one, pow_one] at htot
      have hpos1 : 0 < (1 + Real.exp (-t)) / (1 - Real.exp (-t)) :=
        div_pos (by linarith) (sub_pos.mpr hx1)
      rw [Real.exp_sub, Real.exp_log hpos1, eq_div_iff hpos1.ne', mul_comm]
      exact htot
    have hμ : (∑ p ∈ S.erase (1, 1, 1),
        ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) *
          (2 * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2) /
            (1 - (Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2)) ^ 2))) =
        μn n t - 2 * Real.exp (-t) / (1 - Real.exp (-t) ^ 2) := by
      have htot : (∑ p ∈ S,
          ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) *
            (2 * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2) /
              (1 - (Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2)) ^ 2))) = μn n t := by
        simp only [S, Finset.sum_product]
        unfold μn
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hpow : Real.exp (-t) ^ (i * j * k) = Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow]; ring
      rw [← Finset.add_sum_erase S _ h1mem] at htot
      simp only [mul_one, Nat.cast_one, one_mul, pow_one] at htot
      linarith
    have hV : (∑ p ∈ S.erase (1, 1, 1),
        ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) *
          (2 * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ^ 2 * Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2) /
            (1 - Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2)) ^ 2 -
          (2 * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2) /
            (1 - (Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2)) ^ 2)) ^ 2)) =
        Vn n t - (2 * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
          (2 * Real.exp (-t) / (1 - Real.exp (-t) ^ 2)) ^ 2) := by
      have htot : (∑ p ∈ S,
          ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) *
            (2 * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) ^ 2 * Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2) /
              (1 - Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2)) ^ 2 -
            (2 * ((p.1 * p.2.1 * p.2.2 : ℕ) : ℝ) * Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2) /
              (1 - (Real.exp (-t) ^ (p.1 * p.2.1 * p.2.2)) ^ 2)) ^ 2)) = Vn n t := by
        simp only [S, Finset.sum_product]
        unfold Vn
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        have hpow : Real.exp (-t) ^ (i * j * k) = Real.exp (-t * ((i * j * k : ℕ) : ℝ)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hpow]
      rw [← Finset.add_sum_erase S _ h1mem] at htot
      simp only [mul_one, Nat.cast_one, one_pow, mul_one, one_mul, pow_one] at htot
      linarith
    rw [hZ, hμ, hV] at hR
    exact hR

private lemma log_a_ge_of_chebyshev {n M : ℕ} (hn : 1 ≤ n) (_hMn : M ≤ n) {t Δ : ℝ}
    (ht : 0 < t) (hΔ : 0 < Δ)
    (hfar : ∀ k : ℕ, k ∉ Finset.Icc M n →
      Δ ≤ |(k : ℝ) - (μn n t - 2 * Real.exp (-t) / (1 - Real.exp (-t) ^ 2))|)
    (hvar : Vn n t / Δ ^ 2 ≤ 1 / 2) :
    (M : ℝ) * t + Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t))) - Real.log 2 ≤
      Real.log ((OMA.S_oeis_a318764.a n : ℚ) : ℝ) := by
  obtain ⟨R, hPn, hMom⟩ := Pn_split hn
  have hR := hMom ht
  have hV1 : 0 ≤ 2 * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
      (2 * Real.exp (-t) / (1 - Real.exp (-t) ^ 2)) ^ 2 := by
    have hx0 : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hx1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
    have h1 : 0 < 1 - Real.exp (-t) := sub_pos.mpr hx1
    have h2 : 0 < 1 + Real.exp (-t) := by linarith
    have heq : 1 - Real.exp (-t) ^ 2 = (1 - Real.exp (-t)) * (1 + Real.exp (-t)) := by ring
    rw [heq]
    have hnum : 2 * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
        (2 * Real.exp (-t) / ((1 - Real.exp (-t)) * (1 + Real.exp (-t)))) ^ 2 =
        2 * Real.exp (-t) * (1 + Real.exp (-t) ^ 2) / ((1 - Real.exp (-t)) ^ 2 * (1 + Real.exp (-t)) ^ 2) := by
      field_simp [h1.ne', h2.ne']; ring
    rw [hnum]; positivity
  have hcheb := hR.chebyshev (Real.exp_pos (-t)).le hΔ hfar
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (Vn n t - (2 * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
      (2 * Real.exp (-t) / (1 - Real.exp (-t) ^ 2)) ^ 2)) / Δ ^ 2 := by
    have : (Vn n t - (2 * Real.exp (-t) / (1 - Real.exp (-t)) ^ 2 -
        (2 * Real.exp (-t) / (1 - Real.exp (-t) ^ 2)) ^ 2)) / Δ ^ 2 ≤ Vn n t / Δ ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg Δ)
    linarith
  have hsum_ge : (1 / 2 : ℝ) * Real.exp (Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t)))) ≤
      ∑ k ∈ Finset.Icc M n, coeffR k R * Real.exp (-t) ^ k :=
    le_trans (mul_le_mul_of_nonneg_right hhalf (Real.exp_pos _).le) hcheb
  have hsum_le_a : ∑ k ∈ Finset.Icc M n, coeffR k R * Real.exp (-t) ^ k ≤
      coeffR n (Pn n) * Real.exp (-t) ^ M := by
    have h1 : ∑ k ∈ Finset.Icc M n, coeffR k R * Real.exp (-t) ^ k ≤
        (∑ k ∈ Finset.Icc M n, coeffR k R) * Real.exp (-t) ^ M := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      refine mul_le_mul_of_nonneg_left ?_ (coeffR_nonneg hR.nonneg k)
      exact pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) hk.1
    have h2 : ∑ k ∈ Finset.Icc M n, coeffR k R ≤ coeffR n (Pn n) := by
      rw [hPn]
      unfold coeffR
      rw [PowerSeries.coeff_mul, Rat.cast_sum]
      have h3 : ∑ k ∈ Finset.Icc M n, ((PowerSeries.coeff k R : ℚ) : ℝ) ≤
          ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff (n - k) (F 1) : ℚ) : ℝ) *
            ((PowerSeries.coeff k R : ℚ) : ℝ) := by
        calc ∑ k ∈ Finset.Icc M n, ((PowerSeries.coeff k R : ℚ) : ℝ)
            ≤ ∑ k ∈ Finset.Icc M n, ((PowerSeries.coeff (n - k) (F 1) : ℚ) : ℝ) *
                ((PowerSeries.coeff k R : ℚ) : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hF1 : (1 : ℝ) ≤ ((PowerSeries.coeff (n - k) (F 1) : ℚ) : ℝ) := by
                exact_mod_cast one_le_coeff_F_one (n - k)
              have hR0 : 0 ≤ ((PowerSeries.coeff k R : ℚ) : ℝ) := by exact_mod_cast hR.nonneg k
              nlinarith
          _ ≤ ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff (n - k) (F 1) : ℚ) : ℝ) *
                ((PowerSeries.coeff k R : ℚ) : ℝ) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
              · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
              · exact mul_nonneg (by exact_mod_cast coeff_F_nonneg (le_refl 1) _)
                  (by exact_mod_cast hR.nonneg k)
      have h4 : ∑ k ∈ Finset.range (n + 1), ((PowerSeries.coeff (n - k) (F 1) : ℚ) : ℝ) *
            ((PowerSeries.coeff k R : ℚ) : ℝ) =
          ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
            (((PowerSeries.coeff kl.1 (F 1) : ℚ) * PowerSeries.coeff kl.2 R : ℚ) : ℝ) := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => (((PowerSeries.coeff a (F 1) : ℚ) * PowerSeries.coeff b R : ℚ) : ℝ)) n]
        refine Finset.sum_nbij (fun k => n - k) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
        · intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab; omega
        · intro a ha; simp only [Finset.mem_coe, Finset.mem_range] at ha
          exact ⟨n - a, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro k hk; simp only [Finset.mem_range] at hk
          have hk' : n - (n - k) = k := by omega
          rw [Rat.cast_mul, hk']
      linarith
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (pow_nonneg (Real.exp_pos _).le M))
  have ha_ge : Real.exp ((M : ℝ) * t + Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t))) - Real.log 2) ≤
      coeffR n (Pn n) := by
    have hpow : Real.exp (-t) ^ M = Real.exp (-((M : ℝ) * t)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hcomb := le_trans hsum_ge hsum_le_a
    rw [hpow] at hcomb
    have hmul := mul_le_mul_of_nonneg_right hcomb (Real.exp_pos ((M : ℝ) * t)).le
    have hcan : Real.exp (-((M : ℝ) * t)) * Real.exp ((M : ℝ) * t) = 1 := by
      rw [← Real.exp_add]; simp
    have h1 : coeffR n (Pn n) * Real.exp (-((M : ℝ) * t)) * Real.exp ((M : ℝ) * t) = coeffR n (Pn n) := by
      rw [mul_assoc, hcan, mul_one]
    have h2 : (1 / 2 : ℝ) * Real.exp (Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t)))) *
        Real.exp ((M : ℝ) * t) =
        Real.exp ((M : ℝ) * t + Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t))) - Real.log 2) := by
      conv_rhs => rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [show (M : ℝ) * t + Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t))) =
          (Fn n t - Real.log ((1 + Real.exp (-t)) / (1 - Real.exp (-t)))) + (M : ℝ) * t by ring]
      rw [Real.exp_add]; ring
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) ha_ge
  rw [Real.log_exp] at hlog
  exact hlog

/-! ### Section 5: Asymptotic evaluation and main theorem -/

private noncomputable def z3 : ℝ := (riemannZeta 3).re

private lemma z3_pos : 0 < z3 := lt_of_lt_of_le zero_lt_one zeta3_re_ge_one

private noncomputable def Bstar : ℝ := ((7 / 36 : ℝ) * z3) ^ ((1 : ℝ) / 3)

private noncomputable def Cstar : ℝ := (21 * z3) ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)

private lemma Bstar_pos : 0 < Bstar := Real.rpow_pos_of_pos (by have := z3_pos; positivity) _

private lemma Cstar_pos : 0 < Cstar :=
  div_pos (Real.rpow_pos_of_pos (by have := z3_pos; positivity) _) (Real.rpow_pos_of_pos (by norm_num) _)

private lemma Cstar_eq : Cstar = (3 / 2 : ℝ) * Bstar := by
  have hcube : Cstar ^ 3 = ((3 / 2 : ℝ) * Bstar) ^ 3 := by
    have h1 : Cstar ^ 3 = 21 * z3 / 32 := by
      unfold Cstar
      rw [div_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_natCast _ 3,
          ← Real.rpow_mul (by have := z3_pos; positivity), ← Real.rpow_mul (by norm_num)]
      norm_num
    have h2 : ((3 / 2 : ℝ) * Bstar) ^ 3 = 21 * z3 / 32 := by
      unfold Bstar
      rw [mul_pow, ← Real.rpow_natCast (((7 / 36 : ℝ) * z3) ^ ((1 : ℝ) / 3)) 3,
          ← Real.rpow_mul (by have := z3_pos; positivity)]
      norm_num; ring
    linarith
  have hpos1 : 0 < Cstar := Cstar_pos
  have hpos2 : 0 < (3 / 2 : ℝ) * Bstar := by have := Bstar_pos; positivity
  have hfac : (Cstar - (3 / 2 : ℝ) * Bstar) *
      (Cstar ^ 2 + Cstar * ((3 / 2 : ℝ) * Bstar) + ((3 / 2 : ℝ) * Bstar) ^ 2) = 0 := by linarith
  have hsum_pos : 0 < Cstar ^ 2 + Cstar * ((3 / 2 : ℝ) * Bstar) + ((3 / 2 : ℝ) * Bstar) ^ 2 := by positivity
  rcases mul_eq_zero.mp hfac with h0 | h0
  · linarith
  · linarith

private noncomputable def gAsymp (n : ℕ) : ℝ :=
  (21 * (riemannZeta 3).re) ^ ((1 : ℝ) / 3) *
    Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)

private lemma gAsymp_eq (n : ℕ) :
    gAsymp n = Cstar * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  unfold gAsymp Cstar z3; ring

private noncomputable def tSeq (α : ℝ) (n : ℕ) : ℝ :=
  ((7 / 36 : ℝ) * z3 * α * Real.log (n : ℝ) ^ 2 / (n : ℝ)) ^ ((1 : ℝ) / 3)

private lemma tendsto_log_div_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ p) atTop (𝓝 0) :=
  (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_log_log_div_log_zero :
    Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using h1
  exact h2.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_tSeq_zero {α : ℝ} (_hα : 0 < α) :
    Tendsto (tSeq α) atTop (𝓝 0) := by
  have hinner : Tendsto (fun n : ℕ => (7 / 36 : ℝ) * z3 * α * Real.log (n : ℝ) ^ 2 / (n : ℝ))
      atTop (𝓝 0) := by
    have hlog := tendsto_log_div_rpow_zero (p := (1 / 2 : ℝ)) (by norm_num)
    have hsq : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2)
        atTop (𝓝 (0 ^ 2)) := hlog.pow 2
    simp only [zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have hmul := hsq.const_mul ((7 / 36 : ℝ) * z3 * α)
    simp only [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hnpos.le]
    norm_num; ring
  have hrpow : ContinuousAt (fun x : ℝ => x ^ ((1 : ℝ) / 3)) 0 :=
    Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3) (Or.inr (by norm_num))
  have hcomp := hrpow.tendsto.comp hinner
  rw [Real.zero_rpow (by norm_num : ((1 : ℝ) / 3) ≠ 0)] at hcomp
  exact hcomp

private lemma tendsto_log_inv_tSeq_div_log {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => Real.log (1 / tSeq α n) / Real.log (n : ℝ)) atTop (𝓝 (1 / 3)) := by
  have h1 : Tendsto (fun n : ℕ =>
      (1 / 3 : ℝ) - Real.log ((7 / 36 : ℝ) * z3 * α) / (3 * Real.log (n : ℝ)) -
        (2 / 3 : ℝ) * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (𝓝 (1 / 3 - 0 - (2 / 3) * 0)) := by
    refine (tendsto_const_nhds.sub ?_).sub (tendsto_log_log_div_log_zero.const_mul (2 / 3))
    exact tendsto_const_nhds.div_atTop
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num))
  simp only [sub_zero, mul_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc : 0 < (7 / 36 : ℝ) * z3 * α := by have := z3_pos; positivity
  unfold tSeq
  rw [Real.log_div one_ne_zero (Real.rpow_pos_of_pos (by positivity) _).ne', Real.log_one, zero_sub,
      Real.log_rpow (by positivity), Real.log_div (by positivity) hnpos.ne',
      Real.log_mul hc.ne' (sq_pos_of_pos hlogp).ne', Real.log_pow]
  field_simp [hlogp.ne']; ring

private lemma tSeq_identities {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 3 ≤ n) :
    0 < tSeq α n ∧
    (tSeq α n) ^ 3 = (7 / 36 : ℝ) * z3 * α * Real.log (n : ℝ) ^ 2 / (n : ℝ) ∧
    (n : ℝ) * tSeq α n = (2 / 3 : ℝ) * α ^ ((1 : ℝ) / 3) * gAsymp n ∧
    (7 / 8 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq α n) ^ 2 =
      (1 / 3 : ℝ) * α ^ (-(2 : ℝ) / 3) * gAsymp n ∧
    (7 / 4 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq α n) ^ 3 = (n : ℝ) / α := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hc : 0 < (7 / 36 : ℝ) * z3 := by have := z3_pos; positivity
  have htpos : 0 < tSeq α n := Real.rpow_pos_of_pos (by positivity) _
  have ht3 : (tSeq α n) ^ 3 = (7 / 36 : ℝ) * z3 * α * Real.log (n : ℝ) ^ 2 / (n : ℝ) := by
    unfold tSeq
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have ht_eq : tSeq α n = Bstar * α ^ ((1 : ℝ) / 3) * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) /
      (n : ℝ) ^ ((1 : ℝ) / 3) := by
    unfold tSeq Bstar
    rw [Real.div_rpow (by positivity) hnpos.le,
        Real.mul_rpow (by positivity) (sq_nonneg _),
        Real.mul_rpow hc.le hα.le,
        ← Real.rpow_natCast (Real.log (n : ℝ)) 2,
        ← Real.rpow_mul hlogp.le]
    norm_num
  have hnt : (n : ℝ) * tSeq α n = (2 / 3 : ℝ) * α ^ ((1 : ℝ) / 3) * gAsymp n := by
    rw [ht_eq, gAsymp_eq, Cstar_eq]
    have hnpow : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hnpos _).ne', ← Real.rpow_add hnpos]
      norm_num
    calc (n : ℝ) * (Bstar * α ^ ((1 : ℝ) / 3) * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3))
        = Bstar * α ^ ((1 : ℝ) / 3) * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ = Bstar * α ^ ((1 : ℝ) / 3) * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hnpow]
      _ = (2 / 3 : ℝ) * α ^ ((1 : ℝ) / 3) * ((3 / 2 : ℝ) * Bstar * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
  have hF : (7 / 8 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq α n) ^ 2 =
      (1 / 3 : ℝ) * α ^ (-(2 : ℝ) / 3) * gAsymp n := by
    have hB3 : Bstar ^ 3 = (7 / 36 : ℝ) * z3 := by
      unfold Bstar
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hc.le]; norm_num
    have hα_pow : (α ^ ((1 : ℝ) / 3)) ^ 2 = (α ^ (-(2 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le, ← Real.rpow_neg hα.le]
      norm_num
    have hlog_pow : Real.log (n : ℝ) ^ 2 / (Real.log (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 =
        Real.log (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast (Real.log (n : ℝ) ^ ((2 : ℝ) / 3)) 2,
          ← Real.rpow_natCast (Real.log (n : ℝ)) 2,
          ← Real.rpow_mul hlogp.le, ← Real.rpow_sub hlogp]
      norm_num
    have hn_pow : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnpos.le]; norm_num
    rw [ht_eq, gAsymp_eq, Cstar_eq]
    have h1 : (7 / 8 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 = (1 / 2 : ℝ) * Bstar ^ 3 * Real.log (n : ℝ) ^ 2 := by
      rw [hB3]; ring
    rw [h1, div_pow, mul_pow, mul_pow, hn_pow, hα_pow]
    have hαne : α ^ (-(2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
    have hlogne : (Real.log (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≠ 0 :=
      (sq_pos_of_pos (Real.rpow_pos_of_pos hlogp _)).ne'
    calc (1 / 2 : ℝ) * Bstar ^ 3 * Real.log (n : ℝ) ^ 2 /
          (Bstar ^ 2 * (α ^ (-(2 : ℝ) / 3))⁻¹ * (Real.log (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 / (n : ℝ) ^ ((2 : ℝ) / 3))
        = (1 / 2 : ℝ) * Bstar * α ^ (-(2 : ℝ) / 3) *
            (Real.log (n : ℝ) ^ 2 / (Real.log (n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
          field_simp [Bstar_pos.ne', hαne, hlogne, (Real.rpow_pos_of_pos hnpos _).ne']
      _ = (1 / 2 : ℝ) * Bstar * α ^ (-(2 : ℝ) / 3) * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [hlog_pow]
      _ = (1 / 3 : ℝ) * α ^ (-(2 : ℝ) / 3) *
            ((3 / 2 : ℝ) * Bstar * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
  have hμ : (7 / 4 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq α n) ^ 3 = (n : ℝ) / α := by
    rw [ht3]
    field_simp [z3_pos.ne', hα.ne', hlogp.ne', hnpos.ne']; norm_num
  exact ⟨htpos, ht3, hnt, hF, hμ⟩

private lemma eventually_inv_tSeq_sq_le_n {α : ℝ} (hα : 0 < α) :
    ∀ᶠ n : ℕ in atTop, 1 / (tSeq α n) ^ 2 ≤ (n : ℝ) := by
  have h0 : Tendsto (fun n : ℕ => ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)
  have h0c : Tendsto (fun n : ℕ => (Bstar ^ 2 * α ^ ((2 : ℝ) / 3))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
      atTop (𝓝 0) := by
    have h := h0.const_mul (Bstar ^ 2 * α ^ ((2 : ℝ) / 3))⁻¹
    rwa [mul_zero] at h
  filter_upwards [eventually_ge_atTop 3,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
      h0c.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with n hn hlog1 hsmall
  dsimp only [Function.comp_apply] at hlog1
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp : 0 < Real.log (n : ℝ) := by linarith
  have htpos : 0 < tSeq α n := (tSeq_identities hα hn).1
  have ht3 := (tSeq_identities hα hn).2.1
  have hpow : (1 / (tSeq α n) ^ 2) / (n : ℝ) ≤ (Bstar ^ 2 * α ^ ((2 : ℝ) / 3))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
    have hlog2 : (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 := by nlinarith
    have hB3 : Bstar ^ 3 = (7 / 36 : ℝ) * z3 := by
      unfold Bstar; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by have := z3_pos; positivity)]; norm_num
    have ht_ge : Bstar * α ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ tSeq α n := by
      unfold tSeq Bstar
      rw [← Real.mul_rpow (by have := z3_pos; positivity) hα.le, ← Real.div_rpow (by have := z3_pos; positivity) hnpos.le]
      refine Real.rpow_le_rpow (by have := z3_pos; positivity) ?_ (by norm_num)
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      nlinarith [show 0 ≤ (7 / 36 : ℝ) * z3 * α by have := z3_pos; positivity]
    have hsq : Bstar ^ 2 * α ^ ((2 : ℝ) / 3) / (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (tSeq α n) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by have := Bstar_pos; positivity) ht_ge 2
      rw [div_pow, mul_pow] at h1
      have hα2 : (α ^ ((1 : ℝ) / 3)) ^ 2 = α ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hα.le]; norm_num
      have hn2 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnpos.le]; norm_num
      rwa [hα2, hn2] at h1
    have hinv : 1 / (tSeq α n) ^ 2 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) / (Bstar ^ 2 * α ^ ((2 : ℝ) / 3)) := by
      rw [one_div, inv_le_comm₀ (sq_pos_of_pos htpos) (by have := Bstar_pos; positivity)]
      simpa [inv_div] using hsq
    have hdiv : (1 / (tSeq α n) ^ 2) / (n : ℝ) ≤ ((n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ)) / (Bstar ^ 2 * α ^ ((2 : ℝ) / 3)) := by
      calc (1 / (tSeq α n) ^ 2) / (n : ℝ)
          ≤ ((n : ℝ) ^ ((2 : ℝ) / 3) / (Bstar ^ 2 * α ^ ((2 : ℝ) / 3))) / (n : ℝ) :=
            div_le_div_of_nonneg_right hinv hnpos.le
        _ = ((n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ)) / (Bstar ^ 2 * α ^ ((2 : ℝ) / 3)) := by ring
    have hnpow : (n : ℝ) ^ ((2 : ℝ) / 3) / (n : ℝ) = ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_neg hnpos.le, div_eq_iff hnpos.ne', ← Real.rpow_add_one hnpos.ne']
      norm_num
    rw [hnpow] at hdiv
    linarith [show ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ / (Bstar ^ 2 * α ^ ((2 : ℝ) / 3)) =
      (Bstar ^ 2 * α ^ ((2 : ℝ) / 3))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ by ring]
  have hle1 : (1 / (tSeq α n) ^ 2) / (n : ℝ) ≤ 1 := le_trans hpow hsmall
  rwa [div_le_one hnpos] at hle1

private lemma tendsto_inv_tSeq_pow5_div_n_sq {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (1 / (tSeq α n) ^ 5) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => (Bstar ^ 5 * α ^ ((5 : ℝ) / 3))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
      atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop)).const_mul
        (Bstar ^ 5 * α ^ ((5 : ℝ) / 3))⁻¹
    rwa [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h0
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have := (tSeq_identities hα hn).1
    positivity
  · filter_upwards [eventually_ge_atTop 3,
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1] with n hn hlog1
    dsimp only [Function.comp_apply] at hlog1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have htpos : 0 < tSeq α n := (tSeq_identities hα hn).1
    have ht_ge : Bstar * α ^ ((1 : ℝ) / 3) / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ tSeq α n := by
      unfold tSeq Bstar
      rw [← Real.mul_rpow (by have := z3_pos; positivity) hα.le, ← Real.div_rpow (by have := z3_pos; positivity) hnpos.le]
      refine Real.rpow_le_rpow (by have := z3_pos; positivity) ?_ (by norm_num)
      refine div_le_div_of_nonneg_right ?_ hnpos.le
      nlinarith [show 0 ≤ (7 / 36 : ℝ) * z3 * α by have := z3_pos; positivity, show (1 : ℝ) ≤ Real.log (n : ℝ) ^ 2 by nlinarith]
    have h5 : Bstar ^ 5 * α ^ ((5 : ℝ) / 3) / (n : ℝ) ^ ((5 : ℝ) / 3) ≤ (tSeq α n) ^ 5 := by
      have h1 := pow_le_pow_left₀ (by have := Bstar_pos; positivity) ht_ge 5
      rw [div_pow, mul_pow] at h1
      have hα5 : (α ^ ((1 : ℝ) / 3)) ^ 5 = α ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hα.le]; norm_num
      have hn5 : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 5 = (n : ℝ) ^ ((5 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hnpos.le]; norm_num
      rwa [hα5, hn5] at h1
    have hinv : 1 / (tSeq α n) ^ 5 ≤ (n : ℝ) ^ ((5 : ℝ) / 3) / (Bstar ^ 5 * α ^ ((5 : ℝ) / 3)) := by
      rw [one_div, inv_le_comm₀ (pow_pos htpos 5) (by have := Bstar_pos; positivity)]
      simpa [inv_div] using h5
    have hdiv : (1 / (tSeq α n) ^ 5) / (n : ℝ) ^ 2 ≤
        ((n : ℝ) ^ ((5 : ℝ) / 3) / (n : ℝ) ^ 2) / (Bstar ^ 5 * α ^ ((5 : ℝ) / 3)) := by
      calc (1 / (tSeq α n) ^ 5) / (n : ℝ) ^ 2
          ≤ ((n : ℝ) ^ ((5 : ℝ) / 3) / (Bstar ^ 5 * α ^ ((5 : ℝ) / 3))) / (n : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hinv (sq_nonneg _)
        _ = ((n : ℝ) ^ ((5 : ℝ) / 3) / (n : ℝ) ^ 2) / (Bstar ^ 5 * α ^ ((5 : ℝ) / 3)) := by ring
    have hnpow : (n : ℝ) ^ ((5 : ℝ) / 3) / (n : ℝ) ^ 2 = ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_sub hnpos,
          show (5 : ℝ) / 3 - (2 : ℕ) = -((1 : ℝ) / 3) by norm_num, Real.rpow_neg hnpos.le]
    rw [hnpow] at hdiv
    linarith [show ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ / (Bstar ^ 5 * α ^ ((5 : ℝ) / 3)) =
      (Bstar ^ 5 * α ^ ((5 : ℝ) / 3))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 3))⁻¹ by ring]

private lemma eventually_upper_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log ((OMA.S_oeis_a318764.a n : ℚ) : ℝ) / gAsymp n ≤ 1 + ε := by
  have hratio := tendsto_log_inv_tSeq_div_log zero_lt_one
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm : Tendsto (fun n : ℕ =>
      (Real.log (1 / tSeq 1 n) ^ 2 + 200 * (Real.log (1 / tSeq 1 n) + 2)) / (Real.log (n : ℝ) / 3) ^ 2)
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ =>
        9 * (Real.log (1 / tSeq 1 n) / Real.log (n : ℝ)) ^ 2 +
          1800 * (Real.log (1 / tSeq 1 n) / Real.log (n : ℝ)) / Real.log (n : ℝ) +
          3600 / Real.log (n : ℝ) ^ 2)
        atTop (𝓝 (9 * (1 / 3) ^ 2 + 0 + 0)) := by
      refine ((hratio.pow 2).const_mul 9 |>.add ?_).add ?_
      · exact ((hratio.const_mul 1800).div_atTop hlog_inf)
      · exact tendsto_const_nhds.div_atTop (hlog_inf.atTop_mul_atTop₀ hlog_inf |>.congr fun n => (sq _).symm)
    rw [show (9 : ℝ) * (1 / 3) ^ 2 + 0 + 0 = 1 by norm_num] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hlogp : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    field_simp [hlogp.ne']; ring
  filter_upwards [eventually_ge_atTop 3,
      (tendsto_tSeq_zero zero_lt_one).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      hterm.eventually_le_const (by linarith : (1 : ℝ) < 1 + 3 * ε)] with n hn ht1 hbd
  have ⟨htpos, _, hnt, hF, _⟩ := tSeq_identities zero_lt_one hn
  have hgpos : 0 < gAsymp n := by
    rw [gAsymp_eq]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have := Cstar_pos; positivity
  have hlog_le := log_a_le n htpos
  have hFn := Fn_le n htpos ht1
  have hFn2 : Fn n (tSeq 1 n) ≤ (1 + 3 * ε) * ((1 / 3 : ℝ) * gAsymp n) := by
    have h1 : (7 / 8 : ℝ) * z3 * (Real.log (1 / tSeq 1 n) ^ 2 + 200 * (Real.log (1 / tSeq 1 n) + 2)) / (tSeq 1 n) ^ 2 =
        ((Real.log (1 / tSeq 1 n) ^ 2 + 200 * (Real.log (1 / tSeq 1 n) + 2)) / (Real.log (n : ℝ) / 3) ^ 2) *
          ((7 / 8 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq 1 n) ^ 2) := by
      have hlogp : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      field_simp [hlogp.ne', htpos.ne']
    have hF1 : (7 / 8 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq 1 n) ^ 2 = (1 / 3 : ℝ) * gAsymp n := by
      simpa using hF
    change Fn n (tSeq 1 n) ≤
      (7 / 8 : ℝ) * z3 * (Real.log (1 / tSeq 1 n) ^ 2 + 200 * (Real.log (1 / tSeq 1 n) + 2)) / (tSeq 1 n) ^ 2 at hFn
    rw [h1, hF1] at hFn
    exact le_trans hFn (mul_le_mul_of_nonneg_right hbd (by positivity))
  have hnt1 : (n : ℝ) * tSeq 1 n = (2 / 3 : ℝ) * gAsymp n := by simpa using hnt
  rw [div_le_iff₀ hgpos]
  linarith

private lemma tendsto_quad_log_ratio {α : ℝ} (hα : 0 < α) (c1 c2 : ℝ) :
    Tendsto (fun n : ℕ =>
      (Real.log (1 / tSeq α n) ^ 2 + c1 * Real.log (1 / tSeq α n) + c2) / (Real.log (n : ℝ) / 3) ^ 2)
      atTop (𝓝 1) := by
  have hratio := tendsto_log_inv_tSeq_div_log hα
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ =>
      9 * (Real.log (1 / tSeq α n) / Real.log (n : ℝ)) ^ 2 +
        9 * c1 * (Real.log (1 / tSeq α n) / Real.log (n : ℝ)) / Real.log (n : ℝ) +
        9 * c2 / Real.log (n : ℝ) ^ 2)
      atTop (𝓝 (9 * (1 / 3) ^ 2 + 0 + 0)) := by
    refine ((hratio.pow 2).const_mul 9 |>.add ?_).add ?_
    · exact (hratio.const_mul (9 * c1)).div_atTop hlog_inf
    · exact tendsto_const_nhds.div_atTop (hlog_inf.atTop_mul_atTop₀ hlog_inf |>.congr fun n => (sq _).symm)
  rw [show (9 : ℝ) * (1 / 3) ^ 2 + 0 + 0 = 1 by norm_num] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hlogp : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  field_simp [hlogp.ne']; ring

private lemma tendsto_aux_lower {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ => (2 / tSeq α n) / (n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => (Real.log (4 / tSeq α n) + Real.log 2 + tSeq α n) / gAsymp n) atTop (𝓝 0) := by
  have hratio := tendsto_log_inv_tSeq_div_log hα
  have hlog_inf : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  constructor
  · have h : Tendsto (fun n : ℕ => (1 / (tSeq α n) ^ 2) / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      have h1 := tendsto_inv_tSeq_pow5_div_n_sq hα
      have h2 := (tendsto_tSeq_zero hα).pow 3
      have h12 := h1.mul h2
      rw [show (0 : ℝ) * (0 : ℝ) ^ 3 = 0 by norm_num] at h12
      refine h12.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have htpos := (tSeq_identities hα hn).1
      field_simp [htpos.ne']
    have hsq : Tendsto (fun n : ℕ => 2 * Real.sqrt ((1 / (tSeq α n) ^ 2) / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h).const_mul 2
    refine hsq.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have htpos := (tSeq_identities hα hn).1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [show (1 / (tSeq α n) ^ 2) / (n : ℝ) ^ 2 = (1 / (tSeq α n * (n : ℝ))) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    ring
  · have hg_inf : Tendsto gAsymp atTop atTop := by
      have h1 : Tendsto (fun n : ℕ => Cstar * (n : ℝ) ^ ((2 : ℝ) / 3)) atTop atTop :=
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop).const_mul_atTop Cstar_pos
      refine tendsto_atTop_mono' atTop ?_ h1
      filter_upwards [eventually_ge_atTop 3, hlog_inf.eventually_ge_atTop 1] with n hn hlog1
      rw [gAsymp_eq]
      have h1' : (1 : ℝ) ≤ Real.log (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hlog1 (by norm_num)
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hC0 : 0 ≤ Cstar := Cstar_pos.le
      calc Cstar * (n : ℝ) ^ ((2 : ℝ) / 3)
          = Cstar * 1 * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
        _ ≤ Cstar * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by gcongr
    have h1 : Tendsto (fun n : ℕ => (Real.log 4 + Real.log 2 + tSeq α n) / gAsymp n) atTop (𝓝 0) :=
      ((tendsto_const_nhds.add (tendsto_tSeq_zero hα)).div_atTop hg_inf)
    have h2 : Tendsto (fun n : ℕ => Real.log (1 / tSeq α n) / gAsymp n) atTop (𝓝 0) := by
      have hlog_g : Tendsto (fun n : ℕ => Real.log (n : ℝ) / gAsymp n) atTop (𝓝 0) := by
        have := (tendsto_log_div_rpow_zero (p := (2 / 3 : ℝ)) (by norm_num)).const_mul Cstar⁻¹
        simp only [mul_zero] at this
        refine squeeze_zero' ?_ ?_ this
        · filter_upwards [eventually_ge_atTop 3] with n hn
          have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          rw [gAsymp_eq]; have := Cstar_pos; positivity
        · filter_upwards [eventually_ge_atTop 3, hlog_inf.eventually_ge_atTop 1] with n hn hlog1
          rw [gAsymp_eq]
          have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
          have h1' : (1 : ℝ) ≤ Real.log (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hlog1 (by norm_num)
          have hC0 : 0 ≤ Cstar := Cstar_pos.le
          have hden : Cstar * (n : ℝ) ^ ((2 : ℝ) / 3) ≤
              Cstar * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
            calc Cstar * (n : ℝ) ^ ((2 : ℝ) / 3)
                = Cstar * 1 * (n : ℝ) ^ ((2 : ℝ) / 3) := by ring
              _ ≤ Cstar * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) := by gcongr
          calc Real.log (n : ℝ) / (Cstar * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3))
              ≤ Real.log (n : ℝ) / (Cstar * (n : ℝ) ^ ((2 : ℝ) / 3)) :=
                div_le_div_of_nonneg_left (by linarith) (by have := Cstar_pos; positivity) hden
            _ = Cstar⁻¹ * (Real.log (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 3)) := by ring
      have hmul := hratio.mul hlog_g
      simp only [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with n hn
      have hlogp : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      field_simp [hlogp.ne']
    have htot := h1.add h2
    simp only [add_zero] at htot
    refine htot.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have htpos := (tSeq_identities hα hn).1
    have hlog4 : Real.log (4 / tSeq α n) = Real.log 4 + Real.log (1 / tSeq α n) := by
      rw [show 4 / tSeq α n = 4 * (1 / tSeq α n) by ring, Real.log_mul (by norm_num) (by positivity)]
    rw [hlog4]; ring

private lemma lower_bound_delta_step {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {R n : ℕ} (hn : 3 ≤ n)
    (hSR_ge : (7 / 8 : ℝ) * z3 * (1 - δ / 16) ≤
      ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3)
    (htR : ((2 * R + 1 : ℕ) : ℝ) * tSeq (1 - δ)⁻¹ n ≤ 1 / 2)
    (ht1 : tSeq (1 - δ)⁻¹ n ≤ 1 / 2)
    (hinv2 : 1 / (tSeq (1 - δ)⁻¹ n) ^ 2 ≤ (n : ℝ))
    (hμhi : (Real.log (1 / tSeq (1 - δ)⁻¹ n) ^ 2 + 1600 * (Real.log (1 / tSeq (1 - δ)⁻¹ n) + 2)) /
      (Real.log (n : ℝ) / 3) ^ 2 ≤ 1 + δ / 4)
    (hμlo : 1 - δ / 16 ≤
      (Real.log (1 / tSeq (1 - δ)⁻¹ n) ^ 2 -
        (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105) * (Real.log (1 / tSeq (1 - δ)⁻¹ n) + 1)) /
      (Real.log (n : ℝ) / 3) ^ 2)
    (hFlo : 1 - δ / 2 ≤
      (Real.log (1 / tSeq (1 - δ)⁻¹ n) ^ 2 -
        (2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54) * (Real.log (1 / tSeq (1 - δ)⁻¹ n) + 1)) /
      (Real.log (n : ℝ) / 3) ^ 2)
    (hvarbd : (7680 / (tSeq (1 - δ)⁻¹ n) ^ 5) / ((δ / 8) * (n : ℝ)) ^ 2 ≤ 1 / 2)
    (h1tμ : (2 / tSeq (1 - δ)⁻¹ n) / (n : ℝ) ≤ δ / 16)
    (hlogg : (Real.log (4 / tSeq (1 - δ)⁻¹ n) + Real.log 2 + tSeq (1 - δ)⁻¹ n) / gAsymp n ≤ δ / 2) :
    ((1 - 3 * δ / 2) * (2 / 3 : ℝ) * (1 - δ) ^ (-(1 : ℝ) / 3) +
      (1 / 3 : ℝ) * (1 - δ) ^ ((2 : ℝ) / 3) - δ) ≤
      Real.log ((OMA.S_oeis_a318764.a n : ℚ) : ℝ) / gAsymp n := by
  set α : ℝ := (1 - δ)⁻¹
  have h1mδ : 0 < 1 - δ := by linarith
  have hα : 0 < α := inv_pos.mpr h1mδ
  set S_R := ∑ r ∈ Finset.range R, (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3
  have hSR_pos : 0 < S_R := by
    have : 0 < (7 / 8 : ℝ) * z3 * (1 - δ / 16) := by nlinarith only [z3_pos, hδ1]
    linarith only [this, hSR_ge]
  have hSR_ratio : 1 - δ / 16 ≤ S_R / ((7 / 8 : ℝ) * z3) := by
    rw [le_div_iff₀ (by have := z3_pos; positivity)]; linarith
  have hSR_ratio_nn : 0 ≤ S_R / ((7 / 8 : ℝ) * z3) :=
    div_nonneg hSR_pos.le (by have := z3_pos; positivity)
  set C_R1 : ℝ := 2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54
  set C_R2 : ℝ := 2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105
  have ⟨htpos, _, hnt, hF, hμ⟩ := tSeq_identities hα hn
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hgpos : 0 < gAsymp n := by rw [gAsymp_eq]; have := Cstar_pos; positivity
  have h1term_le : 2 * Real.exp (-tSeq α n) / (1 - Real.exp (-tSeq α n) ^ 2) ≤ 2 / tSeq α n := by
    have he1 : Real.exp (-tSeq α n) ^ 2 = Real.exp (-(2 * tSeq α n)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [he1]
    have hden : tSeq α n ≤ 1 - Real.exp (-(2 * tSeq α n)) := by
      have h1 : 1 + 2 * tSeq α n ≤ Real.exp (2 * tSeq α n) := by linarith [Real.add_one_le_exp (2 * tSeq α n)]
      have h2 : Real.exp (-(2 * tSeq α n)) ≤ 1 / (1 + 2 * tSeq α n) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) h1
      have h3 : 1 - 1 / (1 + 2 * tSeq α n) = 2 * tSeq α n / (1 + 2 * tSeq α n) := by
        field_simp [(by linarith : 1 + 2 * tSeq α n ≠ 0)]; ring
      have h4 : tSeq α n ≤ 2 * tSeq α n / (1 + 2 * tSeq α n) := by
        rw [le_div_iff₀ (by linarith only [htpos])]; nlinarith only [htpos, ht1]
      linarith
    have hnum : 2 * Real.exp (-tSeq α n) ≤ 2 := by
      have : Real.exp (-tSeq α n) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    exact div_le_div₀ (by norm_num) hnum htpos hden
  have hμ_upper : μn n (tSeq α n) ≤ (1 - 3 * δ / 4) * (n : ℝ) := by
    have h1 := μn_le n htpos ht1
    have h2 : (7 / 4 : ℝ) * z3 * (Real.log (1 / tSeq α n) ^ 2 + 1600 * (Real.log (1 / tSeq α n) + 2)) /
        (tSeq α n) ^ 3 =
        ((Real.log (1 / tSeq α n) ^ 2 + 1600 * (Real.log (1 / tSeq α n) + 2)) / (Real.log (n : ℝ) / 3) ^ 2) *
          ((7 / 4 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq α n) ^ 3) := by
      field_simp [hlogp.ne', htpos.ne']
    change μn n (tSeq α n) ≤
      (7 / 4 : ℝ) * z3 * (Real.log (1 / tSeq α n) ^ 2 + 1600 * (Real.log (1 / tSeq α n) + 2)) /
        (tSeq α n) ^ 3 at h1
    rw [h2, hμ] at h1
    have h3 : (n : ℝ) / α = (1 - δ) * (n : ℝ) := by dsimp only [α]; rw [div_inv_eq_mul]; ring
    rw [h3] at h1
    have h4 : (1 + δ / 4) * ((1 - δ) * (n : ℝ)) ≤ (1 - 3 * δ / 4) * (n : ℝ) := by
      have hc : (1 + δ / 4) * (1 - δ) ≤ 1 - 3 * δ / 4 := by nlinarith only [hδ0]
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc hnpos.le
    have h5 := mul_le_mul_of_nonneg_right hμhi (by positivity : 0 ≤ (1 - δ) * (n : ℝ))
    linarith
  have hμ_lower : (1 - 5 * δ / 4) * (n : ℝ) ≤
      μn n (tSeq α n) - 2 * Real.exp (-tSeq α n) / (1 - Real.exp (-tSeq α n) ^ 2) := by
    have h1 := μn_ge n R htpos htR hinv2
    have h2 : 2 * S_R * (Real.log (1 / tSeq α n) ^ 2 - C_R2 * (Real.log (1 / tSeq α n) + 1)) / (tSeq α n) ^ 3 =
        (S_R / ((7 / 8 : ℝ) * z3)) *
          ((Real.log (1 / tSeq α n) ^ 2 - C_R2 * (Real.log (1 / tSeq α n) + 1)) / (Real.log (n : ℝ) / 3) ^ 2) *
          ((7 / 4 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq α n) ^ 3) := by
      field_simp [z3_pos.ne', hlogp.ne', htpos.ne']; ring
    change 2 * S_R * (Real.log (1 / tSeq α n) ^ 2 - C_R2 * (Real.log (1 / tSeq α n) + 1)) / (tSeq α n) ^ 3 ≤
      μn n (tSeq α n) at h1
    rw [h2, hμ] at h1
    have h3 : (n : ℝ) / α = (1 - δ) * (n : ℝ) := by dsimp only [α]; rw [div_inv_eq_mul]; ring
    rw [h3] at h1
    have hprod : (1 - δ / 16) * (1 - δ / 16) ≤
        (S_R / ((7 / 8 : ℝ) * z3)) *
          ((Real.log (1 / tSeq α n) ^ 2 - C_R2 * (Real.log (1 / tSeq α n) + 1)) / (Real.log (n : ℝ) / 3) ^ 2) :=
      mul_le_mul hSR_ratio hμlo (by linarith) hSR_ratio_nn
    have hμ_ge_n : (1 - δ / 16) ^ 2 * ((1 - δ) * (n : ℝ)) ≤ μn n (tSeq α n) := by
      have := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ (1 - δ) * (n : ℝ))
      linarith
    have h1t : 2 * Real.exp (-tSeq α n) / (1 - Real.exp (-tSeq α n) ^ 2) ≤ (δ / 16) * (n : ℝ) := by
      rw [div_le_iff₀ hnpos] at h1tμ
      linarith
    have hsq1 : 1 - δ / 8 ≤ (1 - δ / 16) ^ 2 := by nlinarith only [hδ0]
    have hcoef : 1 - 5 * δ / 4 ≤ (1 - δ / 16) ^ 2 * (1 - δ) - δ / 16 := by nlinarith only [hδ0, hδ1, hsq1]
    have hmul := mul_le_mul_of_nonneg_right hcoef hnpos.le
    linarith only [hmul, hμ_ge_n, h1t, show ((1 - δ / 16) ^ 2 * (1 - δ) - δ / 16) * (n : ℝ) =
      (1 - δ / 16) ^ 2 * ((1 - δ) * (n : ℝ)) - (δ / 16) * (n : ℝ) by ring]
  have h1t_nn : 0 ≤ 2 * Real.exp (-tSeq α n) / (1 - Real.exp (-tSeq α n) ^ 2) := by
    have he1 : Real.exp (-tSeq α n) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [htpos])
    have he0 : 0 < Real.exp (-tSeq α n) := Real.exp_pos (-tSeq α n)
    have : 0 < 1 - Real.exp (-tSeq α n) ^ 2 := by nlinarith only [he0, he1]
    positivity
  set M := Nat.floor ((1 - 3 * δ / 2) * (n : ℝ))
  have hMn : M ≤ n := by
    have : (M : ℝ) ≤ (n : ℝ) :=
      le_trans (Nat.floor_le (by nlinarith only [hδ1, hnpos])) (by nlinarith only [hδ0, hnpos])
    exact_mod_cast this
  have hM_lo : (1 - 3 * δ / 2) * (n : ℝ) - 1 ≤ (M : ℝ) := by
    linarith only [Nat.lt_floor_add_one ((1 - 3 * δ / 2) * (n : ℝ))]
  have hM_hi : (M : ℝ) ≤ (1 - 3 * δ / 2) * (n : ℝ) := Nat.floor_le (by nlinarith only [hδ1, hnpos])
  have hδn : 0 < δ * (n : ℝ) := mul_pos hδ0 hnpos
  have hfar : ∀ k : ℕ, k ∉ Finset.Icc M n →
      (δ / 8) * (n : ℝ) ≤ |(k : ℝ) - (μn n (tSeq α n) - 2 * Real.exp (-tSeq α n) / (1 - Real.exp (-tSeq α n) ^ 2))| := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    push Not at hk
    by_cases hkm : k < M
    · have hkR : (k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkm.le
      rw [abs_of_neg (by linarith only [hδn, hkR, hM_hi, hμ_lower])]
      linarith only [hδn, hkR, hM_hi, hμ_lower]
    · push Not at hkm
      have hkn : n < k := hk hkm
      have hkR : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkn.le
      rw [abs_of_nonneg (by linarith only [hδn, hkR, hμ_upper, h1t_nn])]
      linarith only [hδn, hkR, hμ_upper, h1t_nn]
  have hvar : Vn n (tSeq α n) / ((δ / 8) * (n : ℝ)) ^ 2 ≤ 1 / 2 :=
    le_trans (div_le_div_of_nonneg_right (Vn_le n htpos) (sq_nonneg _)) hvarbd
  have hcheb := log_a_ge_of_chebyshev (by omega) hMn htpos (by positivity) hfar hvar
  have hlog1 : Real.log ((1 + Real.exp (-tSeq α n)) / (1 - Real.exp (-tSeq α n))) ≤ Real.log (4 / tSeq α n) := by
    have hden : tSeq α n / 2 ≤ 1 - Real.exp (-tSeq α n) := by
      have h1 : 1 + tSeq α n ≤ Real.exp (tSeq α n) := by linarith [Real.add_one_le_exp (tSeq α n)]
      have h2 : Real.exp (-tSeq α n) ≤ 1 / (1 + tSeq α n) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) h1
      have h3 : 1 - 1 / (1 + tSeq α n) = tSeq α n / (1 + tSeq α n) := by
        field_simp [(by linarith : 1 + tSeq α n ≠ 0)]; ring
      have h4 : tSeq α n / 2 ≤ tSeq α n / (1 + tSeq α n) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith only [htpos])]; nlinarith only [htpos, ht1]
      linarith
    have hnum : 1 + Real.exp (-tSeq α n) ≤ 2 := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -tSeq α n ≤ 0)]
    refine Real.log_le_log (div_pos (by linarith [Real.exp_pos (-tSeq α n)]) (by linarith)) ?_
    calc (1 + Real.exp (-tSeq α n)) / (1 - Real.exp (-tSeq α n))
        ≤ 2 / (tSeq α n / 2) := div_le_div₀ (by norm_num) hnum (by positivity) hden
      _ = 4 / tSeq α n := by ring
  have hFn_lo : (1 - δ / 16) * (1 - δ / 2) * ((1 / 3 : ℝ) * (1 - δ) ^ ((2 : ℝ) / 3) * gAsymp n) ≤
      Fn n (tSeq α n) := by
    have h1 := Fn_ge n R htpos htR hinv2
    change S_R * (Real.log (1 / tSeq α n) ^ 2 - C_R1 * (Real.log (1 / tSeq α n) + 1)) / (tSeq α n) ^ 2 ≤
      Fn n (tSeq α n) at h1
    have h2 : S_R * (Real.log (1 / tSeq α n) ^ 2 - C_R1 * (Real.log (1 / tSeq α n) + 1)) / (tSeq α n) ^ 2 =
        (S_R / ((7 / 8 : ℝ) * z3)) *
          ((Real.log (1 / tSeq α n) ^ 2 - C_R1 * (Real.log (1 / tSeq α n) + 1)) / (Real.log (n : ℝ) / 3) ^ 2) *
          ((7 / 8 : ℝ) * z3 * (Real.log (n : ℝ) / 3) ^ 2 / (tSeq α n) ^ 2) := by
      field_simp [z3_pos.ne', hlogp.ne', htpos.ne']
    rw [h2, hF] at h1
    have hα_rpow : α ^ (-(2 : ℝ) / 3) = (1 - δ) ^ ((2 : ℝ) / 3) := by
      dsimp only [α]
      rw [Real.inv_rpow h1mδ.le, ← Real.rpow_neg h1mδ.le]
      norm_num
    rw [hα_rpow] at h1
    have hprod : (1 - δ / 16) * (1 - δ / 2) ≤
        (S_R / ((7 / 8 : ℝ) * z3)) *
          ((Real.log (1 / tSeq α n) ^ 2 - C_R1 * (Real.log (1 / tSeq α n) + 1)) / (Real.log (n : ℝ) / 3) ^ 2) :=
      mul_le_mul hSR_ratio hFlo (by linarith) hSR_ratio_nn
    exact le_trans (mul_le_mul_of_nonneg_right hprod (by positivity)) h1
  have hα_rpow1 : α ^ ((1 : ℝ) / 3) = (1 - δ) ^ (-(1 : ℝ) / 3) := by
    dsimp only [α]
    rw [Real.inv_rpow h1mδ.le, ← Real.rpow_neg h1mδ.le]
    norm_num
  have hMt : (1 - 3 * δ / 2) * ((2 / 3 : ℝ) * (1 - δ) ^ (-(1 : ℝ) / 3) * gAsymp n) - tSeq α n ≤
      (M : ℝ) * tSeq α n := by
    have h1 := mul_le_mul_of_nonneg_right hM_lo htpos.le
    rw [sub_mul, one_mul, mul_assoc, hnt, hα_rpow1] at h1
    exact h1
  have herr : Real.log (4 / tSeq α n) + Real.log 2 + tSeq α n ≤ (δ / 2) * gAsymp n := by
    rwa [div_le_iff₀ hgpos] at hlogg
  have h1mδ_le1 : (1 - δ) ^ ((2 : ℝ) / 3) ≤ 1 := Real.rpow_le_one h1mδ.le (by linarith) (by norm_num)
  have hFn_err : (1 / 3 : ℝ) * (1 - δ) ^ ((2 : ℝ) / 3) * gAsymp n - (δ / 2) * gAsymp n ≤ Fn n (tSeq α n) := by
    have hc : 1 - δ ≤ (1 - δ / 16) * (1 - δ / 2) := by nlinarith only [hδ0]
    have hpos : 0 ≤ (1 - δ) ^ ((2 : ℝ) / 3) := by positivity
    have h1 : (1 / 3 : ℝ) * (1 - δ) ^ ((2 : ℝ) / 3) - δ / 2 ≤
        (1 - δ / 16) * (1 - δ / 2) * ((1 / 3 : ℝ) * (1 - δ) ^ ((2 : ℝ) / 3)) := by
      nlinarith only [hc, hpos, h1mδ_le1, hδ0]
    have hmul := mul_le_mul_of_nonneg_right h1 hgpos.le
    linarith only [hmul, hFn_lo]
  rw [le_div_iff₀ hgpos]
  linarith only [hcheb, hlog1, hMt, herr, hFn_err]

private lemma eventually_lower_bound_delta {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∀ᶠ n : ℕ in atTop,
      ((1 - 3 * δ / 2) * (2 / 3 : ℝ) * (1 - δ) ^ (-(1 : ℝ) / 3) +
        (1 / 3 : ℝ) * (1 - δ) ^ ((2 : ℝ) / 3) - δ) ≤
        Real.log ((OMA.S_oeis_a318764.a n : ℚ) : ℝ) / gAsymp n := by
  set α : ℝ := (1 - δ)⁻¹
  have h1mδ : 0 < 1 - δ := by linarith
  have hα : 0 < α := inv_pos.mpr h1mδ
  have hsumm_odd : Summable fun r : ℕ => (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ) ^ 3 :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 3)).comp_injective (fun a b hab => by omega)
  have htend_odd := hsumm_odd.hasSum.tendsto_sum_nat
  rw [tsum_odd_inv_cube] at htend_odd
  have hR_ev := htend_odd.eventually (Ici_mem_nhds
    (show (7 / 8 : ℝ) * z3 * (1 - δ / 16) < (7 / 8 : ℝ) * (riemannZeta 3).re by
      change (7 / 8 : ℝ) * z3 * (1 - δ / 16) < (7 / 8 : ℝ) * z3; nlinarith [z3_pos]))
  obtain ⟨R, hR_ge⟩ := hR_ev.exists
  set C_R1 : ℝ := 2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 54
  set C_R2 : ℝ := 2 * Real.log ((2 * R + 1 : ℕ) : ℝ) + 105
  have hμ_hi_lim : Tendsto (fun n : ℕ =>
      (Real.log (1 / tSeq α n) ^ 2 + 1600 * (Real.log (1 / tSeq α n) + 2)) / (Real.log (n : ℝ) / 3) ^ 2)
      atTop (𝓝 1) :=
    (tendsto_quad_log_ratio hα 1600 3200).congr fun n => by ring
  have hF_lo_lim : Tendsto (fun n : ℕ =>
      (Real.log (1 / tSeq α n) ^ 2 - C_R1 * (Real.log (1 / tSeq α n) + 1)) / (Real.log (n : ℝ) / 3) ^ 2)
      atTop (𝓝 1) :=
    (tendsto_quad_log_ratio hα (-C_R1) (-C_R1)).congr fun n => by ring
  have hμ_lo_lim : Tendsto (fun n : ℕ =>
      (Real.log (1 / tSeq α n) ^ 2 - C_R2 * (Real.log (1 / tSeq α n) + 1)) / (Real.log (n : ℝ) / 3) ^ 2)
      atTop (𝓝 1) :=
    (tendsto_quad_log_ratio hα (-C_R2) (-C_R2)).congr fun n => by ring
  have hvar_lim : Tendsto (fun n : ℕ => (7680 / (tSeq α n) ^ 5) / ((δ / 8) * (n : ℝ)) ^ 2) atTop (𝓝 0) := by
    have h := (tendsto_inv_tSeq_pow5_div_n_sq hα).const_mul (7680 / (δ / 8) ^ 2)
    simp only [mul_zero] at h
    refine h.congr fun n => by ring
  obtain ⟨h1term_μ, hlog_div_g⟩ := tendsto_aux_lower hα
  have htR_lim : Tendsto (fun n : ℕ => ((2 * R + 1 : ℕ) : ℝ) * tSeq α n) atTop (𝓝 0) := by
    have h := (tendsto_tSeq_zero hα).const_mul ((2 * R + 1 : ℕ) : ℝ)
    rwa [mul_zero] at h
  filter_upwards [eventually_ge_atTop 3,
      htR_lim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      (tendsto_tSeq_zero hα).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      eventually_inv_tSeq_sq_le_n hα,
      hμ_hi_lim.eventually_le_const (by linarith : (1 : ℝ) < 1 + δ / 4),
      hμ_lo_lim.eventually (Ici_mem_nhds (by linarith : 1 - δ / 16 < (1 : ℝ))),
      hF_lo_lim.eventually (Ici_mem_nhds (by linarith : 1 - δ / 2 < (1 : ℝ))),
      hvar_lim.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
      h1term_μ.eventually_le_const (by linarith : (0 : ℝ) < δ / 16),
      hlog_div_g.eventually_le_const (by linarith : (0 : ℝ) < δ / 2)]
    with n hn htR ht1 hinv2 hμhi hμlo hFlo hvarbd h1tμ hlogg
  exact lower_bound_delta_step hδ0 hδ1 hn hR_ge htR ht1 hinv2 hμhi hμlo hFlo hvarbd h1tμ hlogg

private lemma eventually_lower_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1 - ε ≤ Real.log ((OMA.S_oeis_a318764.a n : ℚ) : ℝ) / gAsymp n := by
  let φ : ℝ → ℝ := fun d =>
    (1 - 3 * d / 2) * (2 / 3 : ℝ) * (1 - d) ^ (-(1 : ℝ) / 3) +
      (1 / 3 : ℝ) * (1 - d) ^ ((2 : ℝ) / 3) - d
  have hcont : ContinuousAt φ 0 := by
    unfold φ
    have hsub0 : ContinuousAt (fun d : ℝ => 1 - d) 0 := continuousAt_const.sub continuousAt_id
    have h1 : ContinuousAt (fun d : ℝ => (1 - d) ^ (-(1 : ℝ) / 3)) 0 :=
      hsub0.rpow_const (Or.inl (by norm_num))
    have h2 : ContinuousAt (fun d : ℝ => (1 - d) ^ ((2 : ℝ) / 3)) 0 :=
      hsub0.rpow_const (Or.inl (by norm_num))
    exact (((continuousAt_const.sub ((continuousAt_const.mul continuousAt_id).div_const 2)).mul
      continuousAt_const).mul h1).add (continuousAt_const.mul h2) |>.sub continuousAt_id
  have hφ0 : φ 0 = 1 := by simp [φ]; norm_num
  have hmem : Set.Ioi (1 - ε) ∈ 𝓝 (φ 0) := Ioi_mem_nhds (by linarith)
  have hpre := hcont.preimage_mem_nhds hmem
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨r, hr0, hball⟩ := hpre
  set δ := min (r / 2) (1 / 8 : ℝ)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδball : δ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hφδ : 1 - ε < φ δ := hball hδball
  filter_upwards [eventually_lower_bound_delta hδ0 hδ1] with n hn
  exact le_trans hφδ.le hn

private lemma main_proof :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => Real.log ((OMA.S_oeis_a318764.a n : ℚ) : ℝ))
      (fun n : ℕ => (21 * (riemannZeta 3).re) ^ ((1 : ℝ) / 3) *
        Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((5 : ℝ) / 3)) := by
  change Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => Real.log ((OMA.S_oeis_a318764.a n : ℚ) : ℝ)) gAsymp
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    have h_ev := (eventually_upper_bound (by linarith : 0 < ε / 2)).and
      (eventually_lower_bound (by linarith : 0 < ε / 2))
    rw [Filter.eventually_atTop] at h_ev
    obtain ⟨N, hN⟩ := h_ev
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hhi, hlo⟩ := hN n hn
    simp only [Pi.div_apply, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · filter_upwards [eventually_ge_atTop 3] with n hn
    rw [gAsymp_eq]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    exact (by have := Cstar_pos; positivity : 0 < Cstar * Real.log (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3)).ne'

end A318764Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a318764.main :=
  A318764Proof.main_proof
