import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5

/-!
# Hypergraph Alteration Discharge of Sub-Linear 3-AP Regimes on Dyadic Intervals

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5.H2` (dyadic relative density
comparison `(r 4 (2 ^ m) : ℝ) ≤ C₀ * 2 ^ m * (r 3 (2 ^ m) / 2 ^ m) ^ θ` with `θ > 1 / 2`) by
unconditionally discharging the entire sub-linear three-term progression regime
`T(S) ≤ 2 ^ m` with explicit exponent `2 / 3 > 1 / 2`:

1. **`H1` (Unconditional 3-AP hypergraph sampling-deletion bound)**:
   For every `N ≥ 1` and every `S ⊆ Finset.Icc 1 N`,
   `S.card ^ 3 ≤ 64 * max S.card T(S) * (r 3 N) ^ 2`, where `T(S)` is the number of positive-step
   three-term arithmetic progressions `{x, x + d, x + 2 * d} ⊆ S`.
2. **Unconditional `2 / 3`-exponent discharge (`sparse_triples_two_thirds_bound`,
   `rpow_density_mono_of_le`)**:
   Whenever an extremal 4-AP-free subset `S ⊆ Finset.Icc 1 (2 ^ m)` satisfies `T(S) ≤ 2 ^ m`,
   `max S.card T(S) ≤ 2 ^ m` together with `H1` yields
   `(S.card : ℝ) ≤ 4 * 2 ^ m * (r 3 (2 ^ m) / 2 ^ m) ^ (2 / 3 : ℝ)`, which dominates any target
   exponent `θ ≤ 2 / 3` since `0 < r 3 (2 ^ m) / 2 ^ m ≤ 1`.
3. **`H2` (Super-linear 3-AP regime)**:
   Restricts the dyadic relative-density upper bound strictly to 4-AP-free subsets
   `S ⊆ Finset.Icc 1 (2 ^ m)` in the super-linear 3-AP regime `2 ^ m < T(S)` equipped with the
   deletion upper bound `S.card ^ 3 ≤ 64 * T(S) * (r 3 (2 ^ m)) ^ 2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1

open Erdos142 Finset Real
open scoped Classical

/-- Unconditional 3-AP hypergraph sampling-and-deletion inequality on `[1, N]`:
every `S ⊆ Finset.Icc 1 N` (`1 ≤ N`) satisfies
`S.card ^ 3 ≤ 64 * max S.card T(S) * (r 3 N) ^ 2`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), 1 ≤ N → S ⊆ Finset.Icc 1 N →
    S.card ^ 3 ≤
      64 *
        max S.card
          (((S ×ˢ Finset.Icc 1 N).filter
            (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card) *
        (r 3 N) ^ 2

/-- Super-linear 3-AP dyadic relative-density comparison: restricts to 4-AP-free subsets
`S ⊆ Finset.Icc 1 (2 ^ m)` having strictly more than `2 ^ m` positive-step 3-APs and satisfying
`S.card ^ 3 ≤ 64 * T(S) * (r 3 (2 ^ m)) ^ 2`. -/
def H2 : Prop :=
  ∃ θ₀ C₁ : ℝ, ∃ m₀ : ℕ, 1 / 2 < θ₀ ∧ 0 < C₁ ∧
    ∀ (m : ℕ) (S : Finset ℕ), m₀ ≤ m → 1 ≤ m →
      S ⊆ Finset.Icc 1 (2 ^ m) →
      (S : Set ℕ).IsAPOfLengthFree 4 →
      2 ^ m <
        ((S ×ˢ Finset.Icc 1 (2 ^ m)).filter
          (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card →
      S.card ^ 3 ≤
        64 *
          (((S ×ˢ Finset.Icc 1 (2 ^ m)).filter
            (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card) *
          (r 3 (2 ^ m)) ^ 2 →
      (S.card : ℝ) ≤ C₁ * ((2 ^ m : ℕ) : ℝ) * ((r 3 (2 ^ m) : ℝ) / ((2 ^ m : ℕ) : ℝ)) ^ θ₀

/-- Every extremal count `r k N` is at most `N`. -/
lemma r_le_self (k N : ℕ) : r k N ≤ N := by
  obtain ⟨U, hU, _hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5.exists_extremizer k N
  rw [← hcard]
  calc
    U.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hU
    _ = N := by simp

/-- Cube-to-rpow conversion: if `0 ≤ x`, `0 ≤ y`, and `x ^ 3 ≤ 64 * y ^ 2`, then
`x ≤ 4 * y ^ (2 / 3 : ℝ)`. -/
lemma le_four_mul_rpow_two_thirds {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hcube : x ^ 3 ≤ 64 * y ^ 2) :
    x ≤ 4 * y ^ (2 / 3 : ℝ) := by
  by_cases hy0 : y = 0
  · subst hy0
    have hx3 : x ^ 3 ≤ 0 := by linarith
    have hx0 : x = 0 := by
      by_contra hne
      have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hne)
      linarith [pow_pos hx_pos 3]
    rw [hx0]
    positivity
  · have hrhs_cube : (4 * y ^ (2 / 3 : ℝ)) ^ 3 = 64 * y ^ 2 := by
      rw [mul_pow]
      have h4 : (4 : ℝ) ^ 3 = 64 := by norm_num
      have hy_pow : (y ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = y ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast (y ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hy]
        norm_num
      rw [h4, hy_pow, Real.rpow_two]
    rw [← hrhs_cube] at hcube
    have hrhs_nonneg : 0 ≤ 4 * y ^ (2 / 3 : ℝ) := by positivity
    by_contra! hgt
    have hlt_cube : (4 * y ^ (2 / 3 : ℝ)) ^ 3 < x ^ 3 :=
      pow_lt_pow_left₀ hgt hrhs_nonneg (by decide)
    linarith

/-- Unconditional `2 / 3`-exponent bound in the sub-linear 3-AP regime `T(S) ≤ 2 ^ m`. -/
lemma sparse_triples_two_thirds_bound (hdel : H1) {m : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 (2 ^ m))
    (hsparse :
      ((S ×ˢ Finset.Icc 1 (2 ^ m)).filter
        (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card ≤ 2 ^ m) :
    (S.card : ℝ) ≤
      4 * ((2 ^ m : ℕ) : ℝ) * ((r 3 (2 ^ m) : ℝ) / ((2 ^ m : ℕ) : ℝ)) ^ (2 / 3 : ℝ) := by
  have hN1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have hS_le : S.card ≤ 2 ^ m := by
    calc
      S.card ≤ (Finset.Icc 1 (2 ^ m)).card := Finset.card_le_card hS
      _ = 2 ^ m := by simp
  have hmax_le :
      max S.card
        (((S ×ˢ Finset.Icc 1 (2 ^ m)).filter
          (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card) ≤ 2 ^ m :=
    max_le hS_le hsparse
  have hdel_S := hdel (2 ^ m) S hN1 hS
  have hcube_nat : S.card ^ 3 ≤ 64 * 2 ^ m * (r 3 (2 ^ m)) ^ 2 := by
    calc
      S.card ^ 3
          ≤ 64 *
              max S.card
                (((S ×ˢ Finset.Icc 1 (2 ^ m)).filter
                  (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card) *
              (r 3 (2 ^ m)) ^ 2 := hdel_S
      _ ≤ 64 * 2 ^ m * (r 3 (2 ^ m)) ^ 2 := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hmax_le)
  set M : ℝ := ((2 ^ m : ℕ) : ℝ)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hcube_real : (S.card : ℝ) ^ 3 ≤ 64 * M * (r 3 (2 ^ m) : ℝ) ^ 2 := by
    dsimp [M]
    exact_mod_cast hcube_nat
  have hdiv_cube : ((S.card : ℝ) / M) ^ 3 ≤ 64 * ((r 3 (2 ^ m) : ℝ) / M) ^ 2 := by
    rw [div_pow, div_pow]
    have hM3_pos : 0 < M ^ 3 := pow_pos hM_pos 3
    rw [div_le_iff₀ hM3_pos]
    have hrhs_eq : 64 * ((r 3 (2 ^ m) : ℝ) ^ 2 / M ^ 2) * M ^ 3 = 64 * M * (r 3 (2 ^ m) : ℝ) ^ 2 := by
      field_simp [hM_pos.ne']
    linarith
  have hquot_le := le_four_mul_rpow_two_thirds (by positivity) (by positivity) hdiv_cube
  have hmul := mul_le_mul_of_nonneg_right hquot_le hM_pos.le
  have hlhs_simp : (S.card : ℝ) / M * M = (S.card : ℝ) := div_mul_cancel₀ _ hM_pos.ne'
  rw [hlhs_simp] at hmul
  linarith

/-- Decreasing the exponent on a density ratio in `(0, 1]` increases the power:
if `0 < q ≤ 1` and `θ₁ ≤ θ₂`, then `q ^ θ₂ ≤ q ^ θ₁`. -/
lemma rpow_le_rpow_of_le_one {q θ₁ θ₂ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hθ : θ₁ ≤ θ₂) :
    q ^ θ₂ ≤ q ^ θ₁ := by
  rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0]
  apply Real.exp_le_exp.mpr
  have hlog_nonpos : Real.log q ≤ 0 := Real.log_nonpos hq0.le hq1
  exact mul_le_mul_of_nonpos_left hθ hlog_nonpos

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5.H2 := by
  rintro hdel ⟨θ₀, C₁, m₀, hθ₀, hC₁, hsuper⟩
  let θ : ℝ := min (2 / 3 : ℝ) θ₀
  let C₀ : ℝ := max 4 C₁
  let m₁ : ℕ := max 1 m₀
  have hθ_gt : 1 / 2 < θ := lt_min (by norm_num) hθ₀
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by norm_num) (le_max_left (4 : ℝ) C₁)
  refine ⟨θ, C₀, m₁, hθ_gt, hC₀_pos, ?_⟩
  intro m hm₁
  have hm_ge1 : 1 ≤ m := (le_max_left 1 m₀).trans hm₁
  have hm_gem₀ : m₀ ≤ m := (le_max_right 1 m₀).trans hm₁
  obtain ⟨S, hS, hfree, hcard⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5.exists_extremizer 4 (2 ^ m)
  rw [← hcard]
  have hN1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have hr3_pos_nat : 1 ≤ r 3 (2 ^ m) :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5.r_three_pos hN1
  have hr3_le_nat : r 3 (2 ^ m) ≤ 2 ^ m := r_le_self 3 (2 ^ m)
  set M : ℝ := ((2 ^ m : ℕ) : ℝ)
  set q : ℝ := (r 3 (2 ^ m) : ℝ) / M
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hq_pos : 0 < q := by
    dsimp [q]
    have hr3_pos : 0 < (r 3 (2 ^ m) : ℝ) := by exact_mod_cast (by omega : 0 < r 3 (2 ^ m))
    positivity
  have hq_le1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one hM_pos]
    dsimp [M]
    exact_mod_cast hr3_le_nat
  set T : ℕ :=
    ((S ×ˢ Finset.Icc 1 (2 ^ m)).filter
      (fun p => p.1 + p.2 ∈ S ∧ p.1 + 2 * p.2 ∈ S)).card
  by_cases hT : T ≤ 2 ^ m
  · -- Sub-linear 3-AP regime discharged unconditionally via H1
    have h23 := sparse_triples_two_thirds_bound hdel hS hT
    have hq_mono := rpow_le_rpow_of_le_one hq_pos hq_le1 (min_le_left (2 / 3 : ℝ) θ₀)
    have h4_le : (4 : ℝ) ≤ C₀ := le_max_left (4 : ℝ) C₁
    calc
      (S.card : ℝ) ≤ 4 * M * q ^ (2 / 3 : ℝ) := h23
      _ ≤ 4 * M * q ^ θ :=
        mul_le_mul_of_nonneg_left hq_mono (by positivity)
      _ ≤ C₀ * M * q ^ θ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h4_le hM_pos.le) (Real.rpow_pos_of_pos hq_pos θ).le
  · -- Super-linear 3-AP regime: T > 2 ^ m implies max S.card T = T
    have hT_gt : 2 ^ m < T := Nat.lt_of_not_le hT
    have hS_le_M : S.card ≤ 2 ^ m := by
      calc
        S.card ≤ (Finset.Icc 1 (2 ^ m)).card := Finset.card_le_card hS
        _ = 2 ^ m := by simp
    have hmax_eq_T : max S.card T = T := max_eq_right (hS_le_M.trans hT_gt.le)
    have hdel_S := hdel (2 ^ m) S hN1 hS
    change S.card ^ 3 ≤ 64 * max S.card T * (r 3 (2 ^ m)) ^ 2 at hdel_S
    rw [hmax_eq_T] at hdel_S
    have hsup := hsuper m S hm_gem₀ hm_ge1 hS hfree hT_gt hdel_S
    have hq_mono := rpow_le_rpow_of_le_one hq_pos hq_le1 (min_le_right (2 / 3 : ℝ) θ₀)
    have hC₁_le : C₁ ≤ C₀ := le_max_right (4 : ℝ) C₁
    calc
      (S.card : ℝ) ≤ C₁ * M * q ^ θ₀ := hsup
      _ ≤ C₁ * M * q ^ θ :=
        mul_le_mul_of_nonneg_left hq_mono (by positivity)
      _ ≤ C₀ * M * q ^ θ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC₁_le hM_pos.le) (Real.rpow_pos_of_pos hq_pos θ).le

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5_H2_R1
