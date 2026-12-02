import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1
import Mathlib

/-!
Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R3.H1.R1.H2`:
The Kummer exact sequence bounds finite-level `2^n`-Selmer cocycle classes by
`Nat.card E.Point * Nat.card E.tateShafarevich`, independently of `n`.

Credit: @7fff-zip (complete-normed-field formal-group `2^n`-halving & algebraic point
approximation lifting `E(K̄_v)` coboundaries of `2^n`-torsion cocycles to `E(ℚ̄)`,
homogeneous-to-inhomogeneous degree-1 continuous cohomology lift, and fiberwise Kummer bound).
-/

namespace KummerLocalDiv

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

noncomputable section

section ContractingBall

variable {V : Type*} [NormedField V] [CompleteSpace V]

lemma existsUnique_fixed_closedBall (c : V) {r : ℝ} (hr : 0 ≤ r) (f : V → V)
    (hmap : ∀ x : V, ‖x - c‖ ≤ r → ‖f x - c‖ ≤ r)
    (hlip : ∀ x y : V, ‖x - c‖ ≤ r → ‖y - c‖ ≤ r → ‖f x - f y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖) :
    ∃ x : V, (‖x - c‖ ≤ r ∧ f x = x) ∧ ∀ y : V, ‖y - c‖ ≤ r → f y = y → y = x := by
  let B := Metric.closedBall c r
  have : CompleteSpace B := Metric.isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨c, Metric.mem_closedBall_self hr⟩⟩
  have hmem (z : V) : z ∈ B ↔ ‖z - c‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
  let F : B → B := fun x ↦ ⟨f x.1, (hmem _).mpr (hmap x.1 ((hmem _).mp x.2))⟩
  have hF : ContractingWith (1 / 2 : NNReal) F := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
    simp only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    exact hlip x.1 y.1 ((hmem _).mp x.2) ((hmem _).mp y.2)
  let x₀ := hF.fixedPoint F
  have hx₀ : F x₀ = x₀ := hF.fixedPoint_isFixedPt
  refine ⟨x₀.1, ⟨(hmem _).mp x₀.2, congrArg Subtype.val hx₀⟩, fun y hy hfy ↦ ?_⟩
  let y₀ : B := ⟨y, (hmem _).mpr hy⟩
  have hy₀ : F y₀ = y₀ := Subtype.ext hfy
  exact congrArg Subtype.val (hF.fixedPoint_unique hy₀)

lemma exists_sq_near_one [CharZero V] {u : V}
    (hu : ‖u - 1‖ ≤ ‖(2 : V)‖ ^ 2 / 8) :
    ∃ w : V, w ^ 2 = u ∧ ‖w - 1‖ ≤ 2 * ‖u - 1‖ / ‖(2 : V)‖ := by
  have h2ne : (2 : V) ≠ 0 := two_ne_zero
  have h2pos : 0 < ‖(2 : V)‖ := norm_pos_iff.mpr h2ne
  set r₀ : ℝ := ‖(2 : V)‖ / 4
  have hr₀ : 0 ≤ r₀ := by positivity
  let f : V → V := fun t ↦ (u - 1 - t ^ 2) / 2
  obtain ⟨t, ⟨ht_ball, hft⟩, _⟩ := existsUnique_fixed_closedBall (0 : V) hr₀ f
    (fun x hx ↦ by
      simp only [sub_zero] at hx ⊢
      rw [norm_div]
      have h1 : ‖u - 1 - x ^ 2‖ ≤ ‖u - 1‖ + ‖x‖ ^ 2 := by
        calc ‖u - 1 - x ^ 2‖ ≤ ‖u - 1‖ + ‖x ^ 2‖ := norm_sub_le _ _
          _ = ‖u - 1‖ + ‖x‖ ^ 2 := by rw [norm_pow]
      have hx2 : ‖x‖ ^ 2 ≤ r₀ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
      rw [div_le_iff₀ h2pos]
      dsimp [r₀] at hx2 ⊢
      nlinarith)
    (fun x y hx hy ↦ by
      simp only [sub_zero] at hx hy
      have heq : f x - f y = -(x - y) * (x + y) / 2 := by dsimp [f]; ring
      rw [heq, norm_div, norm_mul, norm_neg, div_le_iff₀ h2pos]
      have hxy : ‖x + y‖ ≤ 2 * r₀ := by linarith [norm_add_le x y]
      have hnn : 0 ≤ ‖x - y‖ := norm_nonneg _
      dsimp [r₀] at hxy
      nlinarith)
  simp only [sub_zero] at ht_ball
  refine ⟨1 + t, ?_, ?_⟩
  · have h2t : 2 * t = u - 1 - t ^ 2 := by
      have := congrArg (fun z ↦ 2 * z) hft
      dsimp [f] at this
      rw [mul_div_cancel₀ _ h2ne] at this
      exact this.symm
    linear_combination h2t
  · have heq1 : (1 + t) - 1 = t := by ring
    rw [heq1]
    have ht_eq : ‖t‖ = ‖u - 1 - t ^ 2‖ / ‖(2 : V)‖ := by
      conv_lhs => rw [← hft]
      exact norm_div _ _
    have hsub : ‖u - 1 - t ^ 2‖ ≤ ‖u - 1‖ + r₀ * ‖t‖ := by
      calc ‖u - 1 - t ^ 2‖ ≤ ‖u - 1‖ + ‖t ^ 2‖ := norm_sub_le _ _
        _ = ‖u - 1‖ + ‖t‖ * ‖t‖ := by rw [norm_pow, sq]
        _ ≤ ‖u - 1‖ + r₀ * ‖t‖ := by gcongr
    have hmul : ‖t‖ * ‖(2 : V)‖ ≤ ‖u - 1‖ + (‖(2 : V)‖ / 4) * ‖t‖ := by
      have hle : ‖t‖ ≤ (‖u - 1‖ + r₀ * ‖t‖) / ‖(2 : V)‖ :=
        ht_eq.le.trans (div_le_div_of_nonneg_right hsub h2pos.le)
      have := (le_div_iff₀ h2pos).mp hle
      dsimp [r₀] at this
      linarith
    rw [le_div_iff₀ h2pos]
    linarith [norm_nonneg (u - 1)]

end ContractingBall

section NormHelpers

variable {V : Type*} [NormedField V]

def shortCurve (A B : V) : WeierstrassCurve.Affine V := ⟨0, 0, 0, A, B⟩

lemma pow_norm_le_of_le_one {z : V} (hz1 : ‖z‖ ≤ 1) {k : ℕ} (hk : 1 ≤ k) :
    ‖z ^ k‖ ≤ ‖z‖ := by
  rw [norm_pow]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add, pow_one]
  exact mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg z) hz1)

lemma norm_pow_sub_pow_le {z₁ z₂ : V} (hz1 : ‖z₁‖ ≤ 1) (hz2 : ‖z₂‖ ≤ 1) :
    ∀ k : ℕ, ‖z₁ ^ k - z₂ ^ k‖ ≤ (k : ℝ) * ‖z₁ - z₂‖
  | 0 => by simp
  | k + 1 => by
    have heq : z₁ ^ (k + 1) - z₂ ^ (k + 1) = (z₁ - z₂) * z₁ ^ k + z₂ * (z₁ ^ k - z₂ ^ k) := by
      ring
    calc ‖z₁ ^ (k + 1) - z₂ ^ (k + 1)‖
        ≤ ‖(z₁ - z₂) * z₁ ^ k‖ + ‖z₂ * (z₁ ^ k - z₂ ^ k)‖ := by rw [heq]; exact norm_add_le _ _
      _ = ‖z₁ - z₂‖ * ‖z₁‖ ^ k + ‖z₂‖ * ‖z₁ ^ k - z₂ ^ k‖ := by
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ ‖z₁ - z₂‖ * 1 + 1 * ((k : ℝ) * ‖z₁ - z₂‖) := by
          gcongr
          · exact pow_le_one₀ (norm_nonneg z₁) hz1
          · exact norm_pow_sub_pow_le hz1 hz2 k
      _ = ((k + 1 : ℕ) : ℝ) * ‖z₁ - z₂‖ := by push_cast; ring

def boundM (A B : V) : ℝ := 1 + ‖A‖ + ‖B‖

lemma one_le_boundM (A B : V) : 1 ≤ boundM A B := by
  unfold boundM; linarith [norm_nonneg A, norm_nonneg B]

lemma boundM_pos (A B : V) : 0 < boundM A B :=
  lt_of_lt_of_le zero_lt_one (one_le_boundM A B)

def radU (A B : V) : ℝ := 1 / (100 * boundM A B)

lemma radU_pos (A B : V) : 0 < radU A B := by
  unfold radU; have := boundM_pos A B; positivity

lemma radU_le_inv100 (A B : V) : radU A B ≤ 1 / 100 := by
  unfold radU
  have h1 := one_le_boundM A B
  exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)

lemma radU_le_one (A B : V) : radU A B ≤ 1 :=
  (radU_le_inv100 A B).trans (by norm_num)

lemma norm_sub_one_bounds {u : V} {δ : ℝ} (h : ‖u - 1‖ ≤ δ) :
    1 - δ ≤ ‖u‖ ∧ ‖u‖ ≤ 1 + δ := by
  have h1 : ‖(1 : V)‖ ≤ ‖u - 1‖ + ‖u‖ := by
    have : (1 : V) = -(u - 1) + u := by ring
    calc ‖(1 : V)‖ = ‖-(u - 1) + u‖ := by rw [← this]
      _ ≤ ‖-(u - 1)‖ + ‖u‖ := norm_add_le _ _
      _ = ‖u - 1‖ + ‖u‖ := by rw [norm_neg]
  have h2 : ‖u‖ ≤ ‖u - 1‖ + ‖(1 : V)‖ := by
    have : u = (u - 1) + 1 := by ring
    calc ‖u‖ = ‖(u - 1) + 1‖ := by rw [← this]
      _ ≤ ‖u - 1‖ + ‖(1 : V)‖ := norm_add_le _ _
  rw [norm_one] at h1 h2
  exact ⟨by linarith, by linarith⟩

lemma sq_div_cube_near_one {a b : V} (ha : ‖a - 1‖ ≤ 1 / 30) (hb : ‖b - 1‖ ≤ 1 / 30) :
    ‖b ^ 2 / a ^ 3 - 1‖ ≤ 1 / 2 := by
  obtain ⟨ha_lo, ha_hi⟩ := norm_sub_one_bounds ha
  obtain ⟨_, hb_hi⟩ := norm_sub_one_bounds hb
  have ha_pos : 0 < ‖a‖ := by linarith
  have ha_ne : a ≠ 0 := norm_ne_zero_iff.mp ha_pos.ne'
  have heq : b ^ 2 / a ^ 3 - 1 =
      ((b - 1) * (b + 1) - (a - 1) * (a ^ 2 + a + 1)) / a ^ 3 := by
    field_simp [ha_ne]; ring
  rw [heq, norm_div, norm_pow]
  have ha3_pos : 0 < ‖a‖ ^ 3 := pow_pos ha_pos 3
  rw [div_le_iff₀ ha3_pos]
  have hb1 : ‖b + 1‖ ≤ 3 := by linarith [norm_add_le b 1, norm_one (α := V)]
  have ha2 : ‖a ^ 2 + a + 1‖ ≤ 6 := by
    calc ‖a ^ 2 + a + 1‖ ≤ ‖a ^ 2 + a‖ + ‖(1 : V)‖ := norm_add_le _ _
      _ ≤ ‖a ^ 2‖ + ‖a‖ + 1 := by rw [norm_one]; linarith [norm_add_le (a ^ 2) a]
      _ = ‖a‖ ^ 2 + ‖a‖ + 1 := by rw [norm_pow]
      _ ≤ 6 := by nlinarith
  have hnum : ‖(b - 1) * (b + 1) - (a - 1) * (a ^ 2 + a + 1)‖ ≤ 9 / 30 := by
    calc ‖(b - 1) * (b + 1) - (a - 1) * (a ^ 2 + a + 1)‖
        ≤ ‖(b - 1) * (b + 1)‖ + ‖(a - 1) * (a ^ 2 + a + 1)‖ := norm_sub_le _ _
      _ = ‖b - 1‖ * ‖b + 1‖ + ‖a - 1‖ * ‖a ^ 2 + a + 1‖ := by rw [norm_mul, norm_mul]
      _ ≤ (1 / 30) * 3 + (1 / 30) * 6 := by gcongr
      _ = 9 / 30 := by norm_num
  have hden : (24389 / 27000 : ℝ) ≤ ‖a‖ ^ 3 := by
    have h29 : (29 / 30 : ℝ) ≤ ‖a‖ := by linarith
    calc (24389 / 27000 : ℝ) = (29 / 30 : ℝ) ^ 3 := by norm_num
      _ ≤ ‖a‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h29 3
  linarith

lemma norm_natCast_le_self : ∀ n : ℕ, ‖(n : V)‖ ≤ (n : ℝ)
  | 0 => by simp
  | n + 1 => by
    push_cast
    calc ‖(n : V) + 1‖ ≤ ‖(n : V)‖ + ‖(1 : V)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) + 1 := by rw [norm_one]; linarith [norm_natCast_le_self n]

end NormHelpers

section ShortFormalHalving

variable {V : Type*} [NormedField V] [CompleteSpace V]

lemma uPhi_contract (A B z : V) (hz : ‖z‖ ≤ radU A B) :
    ∃ u : V, (‖u - 1‖ ≤ (1 / 2 : ℝ) ∧ 1 + A * z ^ 4 * u ^ 2 + B * z ^ 6 * u ^ 3 = u) ∧
      ∀ v : V, ‖v - 1‖ ≤ (1 / 2 : ℝ) → 1 + A * z ^ 4 * v ^ 2 + B * z ^ 6 * v ^ 3 = v → v = u := by
  have hz1 : ‖z‖ ≤ 1 := hz.trans (radU_le_one A B)
  have hz4 : ‖z ^ 4‖ ≤ radU A B := (pow_norm_le_of_le_one hz1 (by omega)).trans hz
  have hz6 : ‖z ^ 6‖ ≤ radU A B := (pow_norm_le_of_le_one hz1 (by omega)).trans hz
  have hrad_nn : 0 ≤ radU A B := (radU_pos A B).le
  have hMr : boundM A B * radU A B = 1 / 100 := by
    unfold radU; have := boundM_pos A B; field_simp
  refine existsUnique_fixed_closedBall (1 : V) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (fun u ↦ 1 + A * z ^ 4 * u ^ 2 + B * z ^ 6 * u ^ 3) ?_ ?_
  · intro u hu
    have hu_norm : ‖u‖ ≤ 2 := by linarith [(norm_sub_one_bounds hu).2]
    have heq : 1 + A * z ^ 4 * u ^ 2 + B * z ^ 6 * u ^ 3 - 1 =
        A * z ^ 4 * u ^ 2 + B * z ^ 6 * u ^ 3 := by ring
    rw [heq]
    have hu2 : ‖u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u]
    have hu3 : ‖u‖ ^ 3 ≤ 8 := by nlinarith [norm_nonneg u, sq_nonneg ‖u‖]
    have hA_part : ‖A‖ * ‖z ^ 4‖ * ‖u‖ ^ 2 ≤ ‖A‖ * radU A B * 4 := by gcongr
    have hB_part : ‖B‖ * ‖z ^ 6‖ * ‖u‖ ^ 3 ≤ ‖B‖ * radU A B * 8 := by gcongr
    calc ‖A * z ^ 4 * u ^ 2 + B * z ^ 6 * u ^ 3‖
        ≤ ‖A * z ^ 4 * u ^ 2‖ + ‖B * z ^ 6 * u ^ 3‖ := norm_add_le _ _
      _ = ‖A‖ * ‖z ^ 4‖ * ‖u‖ ^ 2 + ‖B‖ * ‖z ^ 6‖ * ‖u‖ ^ 3 := by
          simp only [norm_mul, norm_pow]
      _ ≤ ‖A‖ * radU A B * 4 + ‖B‖ * radU A B * 8 := add_le_add hA_part hB_part
      _ ≤ 8 * (boundM A B * radU A B) := by
          unfold boundM; nlinarith [norm_nonneg A, norm_nonneg B]
      _ ≤ 1 / 2 := by rw [hMr]; norm_num
  · intro u₁ u₂ hu₁ hu₂
    have hu1_norm : ‖u₁‖ ≤ 2 := by linarith [(norm_sub_one_bounds hu₁).2]
    have hu2_norm : ‖u₂‖ ≤ 2 := by linarith [(norm_sub_one_bounds hu₂).2]
    have heq : (1 + A * z ^ 4 * u₁ ^ 2 + B * z ^ 6 * u₁ ^ 3) -
        (1 + A * z ^ 4 * u₂ ^ 2 + B * z ^ 6 * u₂ ^ 3) =
        (u₁ - u₂) * (A * z ^ 4 * (u₁ + u₂) + B * z ^ 6 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)) := by ring
    rw [heq, norm_mul, mul_comm]
    gcongr
    have hsum1 : ‖u₁ + u₂‖ ≤ 4 := by linarith [norm_add_le u₁ u₂]
    have hsum2 : ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ ≤ 12 := by
      calc ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖
          ≤ ‖u₁ ^ 2 + u₁ * u₂‖ + ‖u₂ ^ 2‖ := norm_add_le _ _
        _ ≤ ‖u₁ ^ 2‖ + ‖u₁ * u₂‖ + ‖u₂ ^ 2‖ := by linarith [norm_add_le (u₁ ^ 2) (u₁ * u₂)]
        _ = ‖u₁‖ ^ 2 + ‖u₁‖ * ‖u₂‖ + ‖u₂‖ ^ 2 := by simp only [norm_pow, norm_mul]
        _ ≤ 12 := by nlinarith [norm_nonneg u₁, norm_nonneg u₂]
    have hA_part : ‖A‖ * ‖z ^ 4‖ * ‖u₁ + u₂‖ ≤ ‖A‖ * radU A B * 4 := by gcongr
    have hB_part : ‖B‖ * ‖z ^ 6‖ * ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ ≤ ‖B‖ * radU A B * 12 := by gcongr
    calc ‖A * z ^ 4 * (u₁ + u₂) + B * z ^ 6 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)‖
        ≤ ‖A * z ^ 4 * (u₁ + u₂)‖ + ‖B * z ^ 6 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)‖ := norm_add_le _ _
      _ = ‖A‖ * ‖z ^ 4‖ * ‖u₁ + u₂‖ + ‖B‖ * ‖z ^ 6‖ * ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ := by
          simp only [norm_mul]
      _ ≤ ‖A‖ * radU A B * 4 + ‖B‖ * radU A B * 12 := add_le_add hA_part hB_part
      _ ≤ 12 * (boundM A B * radU A B) := by
          unfold boundM; nlinarith [norm_nonneg A, norm_nonneg B]
      _ ≤ 1 / 2 := by rw [hMr]; norm_num

def uOf (A B z : V) : V :=
  if hz : ‖z‖ ≤ radU A B then (uPhi_contract A B z hz).choose else 1

lemma uOf_spec {A B z : V} (hz : ‖z‖ ≤ radU A B) :
    ‖uOf A B z - 1‖ ≤ (1 / 2 : ℝ) ∧
      1 + A * z ^ 4 * (uOf A B z) ^ 2 + B * z ^ 6 * (uOf A B z) ^ 3 = uOf A B z := by
  unfold uOf; rw [dif_pos hz]; exact (uPhi_contract A B z hz).choose_spec.1

lemma uOf_unique {A B z v : V} (hz : ‖z‖ ≤ radU A B) (hv : ‖v - 1‖ ≤ (1 / 2 : ℝ))
    (heq : 1 + A * z ^ 4 * v ^ 2 + B * z ^ 6 * v ^ 3 = v) :
    v = uOf A B z := by
  unfold uOf; rw [dif_pos hz]; exact (uPhi_contract A B z hz).choose_spec.2 v hv heq

lemma uOf_zero (A B : V) : uOf A B 0 = 1 := by
  have hz0 : ‖(0 : V)‖ ≤ radU A B := by rw [norm_zero]; exact (radU_pos A B).le
  exact (uOf_unique hz0 (by simp) (by simp)).symm

lemma uOf_norm_bounds {A B z : V} (hz : ‖z‖ ≤ radU A B) :
    (1 / 2 : ℝ) ≤ ‖uOf A B z‖ ∧ ‖uOf A B z‖ ≤ 2 := by
  obtain ⟨hlo, hhi⟩ := norm_sub_one_bounds (uOf_spec hz).1
  exact ⟨by linarith, by linarith⟩

lemma uOf_ne_zero {A B z : V} (hz : ‖z‖ ≤ radU A B) : uOf A B z ≠ 0 := by
  intro h0; have := (uOf_norm_bounds hz).1; simp [h0] at this; linarith

lemma uOf_lipschitz {A B z₁ z₂ : V} (hz₁ : ‖z₁‖ ≤ radU A B) (hz₂ : ‖z₂‖ ≤ radU A B) :
    ‖uOf A B z₁ - uOf A B z₂‖ ≤ 128 * boundM A B * ‖z₁ - z₂‖ := by
  set u₁ := uOf A B z₁
  set u₂ := uOf A B z₂
  have h1 := (uOf_spec hz₁).2
  have h2 := (uOf_spec hz₂).2
  have hz1_1 : ‖z₁‖ ≤ 1 := hz₁.trans (radU_le_one A B)
  have hz2_1 : ‖z₂‖ ≤ 1 := hz₂.trans (radU_le_one A B)
  have hz1_4 : ‖z₁ ^ 4‖ ≤ radU A B := (pow_norm_le_of_le_one hz1_1 (by omega)).trans hz₁
  have hz1_6 : ‖z₁ ^ 6‖ ≤ radU A B := (pow_norm_le_of_le_one hz1_1 (by omega)).trans hz₁
  have hu1_2 : ‖u₁‖ ≤ 2 := (uOf_norm_bounds hz₁).2
  have hu2_2 : ‖u₂‖ ≤ 2 := (uOf_norm_bounds hz₂).2
  have hrad_nn : 0 ≤ radU A B := (radU_pos A B).le
  have hMr : boundM A B * radU A B = 1 / 100 := by
    unfold radU; have := boundM_pos A B; field_simp
  have hdiff : u₁ - u₂ =
      (u₁ - u₂) * (A * z₁ ^ 4 * (u₁ + u₂) + B * z₁ ^ 6 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)) +
      (A * (z₁ ^ 4 - z₂ ^ 4) * u₂ ^ 2 + B * (z₁ ^ 6 - z₂ ^ 6) * u₂ ^ 3) := by
    linear_combination -h1 + h2
  have hpart1 : ‖(u₁ - u₂) * (A * z₁ ^ 4 * (u₁ + u₂) +
      B * z₁ ^ 6 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2))‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ := by
    rw [norm_mul, mul_comm]
    gcongr
    have hs1 : ‖u₁ + u₂‖ ≤ 4 := by linarith [norm_add_le u₁ u₂]
    have hs2 : ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ ≤ 12 := by
      calc ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖
          ≤ ‖u₁ ^ 2 + u₁ * u₂‖ + ‖u₂ ^ 2‖ := norm_add_le _ _
        _ ≤ ‖u₁ ^ 2‖ + ‖u₁ * u₂‖ + ‖u₂ ^ 2‖ := by linarith [norm_add_le (u₁ ^ 2) (u₁ * u₂)]
        _ = ‖u₁‖ ^ 2 + ‖u₁‖ * ‖u₂‖ + ‖u₂‖ ^ 2 := by simp only [norm_pow, norm_mul]
        _ ≤ 12 := by nlinarith [norm_nonneg u₁, norm_nonneg u₂]
    have hA_p : ‖A‖ * ‖z₁ ^ 4‖ * ‖u₁ + u₂‖ ≤ ‖A‖ * radU A B * 4 := by gcongr
    have hB_p : ‖B‖ * ‖z₁ ^ 6‖ * ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ ≤ ‖B‖ * radU A B * 12 := by gcongr
    calc ‖A * z₁ ^ 4 * (u₁ + u₂) + B * z₁ ^ 6 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)‖
        ≤ ‖A * z₁ ^ 4 * (u₁ + u₂)‖ + ‖B * z₁ ^ 6 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2)‖ := norm_add_le _ _
      _ = ‖A‖ * ‖z₁ ^ 4‖ * ‖u₁ + u₂‖ + ‖B‖ * ‖z₁ ^ 6‖ * ‖u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2‖ := by
          simp only [norm_mul]
      _ ≤ ‖A‖ * radU A B * 4 + ‖B‖ * radU A B * 12 := add_le_add hA_p hB_p
      _ ≤ 12 * (boundM A B * radU A B) := by
          unfold boundM; nlinarith [norm_nonneg A, norm_nonneg B]
      _ ≤ 1 / 2 := by rw [hMr]; norm_num
  have hpart2 : ‖A * (z₁ ^ 4 - z₂ ^ 4) * u₂ ^ 2 + B * (z₁ ^ 6 - z₂ ^ 6) * u₂ ^ 3‖ ≤
      64 * boundM A B * ‖z₁ - z₂‖ := by
    have hd4 := norm_pow_sub_pow_le hz1_1 hz2_1 4
    have hd6 := norm_pow_sub_pow_le hz1_1 hz2_1 6
    have hu2_sq : ‖u₂‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u₂]
    have hu2_cu : ‖u₂‖ ^ 3 ≤ 8 := by nlinarith [norm_nonneg u₂, sq_nonneg ‖u₂‖]
    have hA_p : ‖A‖ * ‖z₁ ^ 4 - z₂ ^ 4‖ * ‖u₂‖ ^ 2 ≤ ‖A‖ * ((4 : ℕ) * ‖z₁ - z₂‖) * 4 := by gcongr
    have hB_p : ‖B‖ * ‖z₁ ^ 6 - z₂ ^ 6‖ * ‖u₂‖ ^ 3 ≤ ‖B‖ * ((6 : ℕ) * ‖z₁ - z₂‖) * 8 := by gcongr
    calc ‖A * (z₁ ^ 4 - z₂ ^ 4) * u₂ ^ 2 + B * (z₁ ^ 6 - z₂ ^ 6) * u₂ ^ 3‖
        ≤ ‖A * (z₁ ^ 4 - z₂ ^ 4) * u₂ ^ 2‖ + ‖B * (z₁ ^ 6 - z₂ ^ 6) * u₂ ^ 3‖ := norm_add_le _ _
      _ = ‖A‖ * ‖z₁ ^ 4 - z₂ ^ 4‖ * ‖u₂‖ ^ 2 + ‖B‖ * ‖z₁ ^ 6 - z₂ ^ 6‖ * ‖u₂‖ ^ 3 := by
          simp only [norm_mul, norm_pow]
      _ ≤ ‖A‖ * ((4 : ℕ) * ‖z₁ - z₂‖) * 4 + ‖B‖ * ((6 : ℕ) * ‖z₁ - z₂‖) * 8 := add_le_add hA_p hB_p
      _ ≤ 64 * boundM A B * ‖z₁ - z₂‖ := by
          unfold boundM; push_cast; nlinarith [norm_nonneg (z₁ - z₂), norm_nonneg A, norm_nonneg B]
  have htot : ‖u₁ - u₂‖ ≤ (1 / 2 : ℝ) * ‖u₁ - u₂‖ + 64 * boundM A B * ‖z₁ - z₂‖ := by
    calc ‖u₁ - u₂‖ ≤ ‖(u₁ - u₂) * (A * z₁ ^ 4 * (u₁ + u₂) +
            B * z₁ ^ 6 * (u₁ ^ 2 + u₁ * u₂ + u₂ ^ 2))‖ +
          ‖A * (z₁ ^ 4 - z₂ ^ 4) * u₂ ^ 2 + B * (z₁ ^ 6 - z₂ ^ 6) * u₂ ^ 3‖ := by
          conv_lhs => rw [hdiff]
          exact norm_add_le _ _
      _ ≤ _ := add_le_add hpart1 hpart2
  linarith

def ptOf (A B : V) [(shortCurve A B).IsElliptic] (z : V) :
    (shortCurve A B).Point :=
  if hz0 : z = 0 ∨ ¬ (‖z‖ ≤ radU A B) then 0 else
    let hz : ‖z‖ ≤ radU A B := not_not.mp (not_or.mp hz0).2
    let hne : z ≠ 0 := (not_or.mp hz0).1
    let u := uOf A B z
    have hu : u ≠ 0 := uOf_ne_zero hz
    have heq : (shortCurve A B).Equation (1 / (z ^ 2 * u)) (-1 / (z ^ 3 * u)) := by
      have hu_eq := (uOf_spec hz).2
      rw [Affine.equation_iff]
      dsimp [shortCurve]
      field_simp [hne, hu]
      linear_combination -hu_eq
    Affine.Point.some (1 / (z ^ 2 * u)) (-1 / (z ^ 3 * u))
      ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (shortCurve A B).isUnit_Δ.ne_zero).mp heq)

lemma ptOf_zero (A B : V) [(shortCurve A B).IsElliptic] :
    ptOf A B 0 = 0 := by
  unfold ptOf; simp

lemma ptOf_of_coords {A B x y : V} [(shortCurve A B).IsElliptic]
    (hns : (shortCurve A B).Nonsingular x y) (hy : y ≠ 0)
    (hz : ‖-x / y‖ ≤ radU A B)
    (hu : ‖(-1 / y) / (-x / y) ^ 3 - 1‖ ≤ (1 / 2 : ℝ)) :
    Affine.Point.some x y hns = ptOf A B (-x / y) := by
  by_cases hx0 : x = 0
  · subst hx0
    exfalso
    simp only [neg_zero, zero_div, zero_pow (by omega : 3 ≠ 0), div_zero, zero_sub, norm_neg,
      norm_one] at hu
    norm_num at hu
  have hzne : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy
  set z := -x / y
  set v := (-1 / y) / z ^ 3
  have hv_eq : 1 + A * z ^ 4 * v ^ 2 + B * z ^ 6 * v ^ 3 = v := by
    have heq := (Affine.nonsingular_iff x y).mp hns |>.1
    rw [Affine.equation_iff] at heq
    dsimp [shortCurve] at heq
    dsimp [v, z]
    field_simp [hx0, hy]
    linear_combination -heq
  have hv_u : v = uOf A B z := uOf_unique hz hu hv_eq
  unfold ptOf
  have hcond : ¬ (z = 0 ∨ ¬ (‖z‖ ≤ radU A B)) := fun h ↦
    h.elim hzne (fun hn ↦ hn hz)
  rw [dif_neg hcond]
  simp only [Affine.Point.some.injEq]
  rw [← hv_u]
  dsimp [v, z]
  constructor
  · field_simp [hx0, hy]
  · field_simp [hx0, hy]

def dblNx (A B z u : V) : V :=
  1 - 2 * A * z ^ 4 * u ^ 2 - 8 * B * z ^ 6 * u ^ 3 + A ^ 2 * z ^ 8 * u ^ 4

def dblNy (A B z u : V) : V :=
  -((3 + A * z ^ 4 * u ^ 2) * (dblNx A B z u - 4 * u) + 8 * u ^ 2)

def dblZ (A B z : V) : V :=
  2 * z * (uOf A B z * dblNx A B z (uOf A B z)) / dblNy A B z (uOf A B z)

omit [CompleteSpace V] in
lemma dbl_algebra {A B z u : V} (hz : z ≠ 0) (hu : u ≠ 0)
    (hNx : dblNx A B z u ≠ 0) (hNy : dblNy A B z u ≠ 0) (h2 : (2 : V) ≠ 0)
    (hu_eq : 1 + A * z ^ 4 * u ^ 2 + B * z ^ 6 * u ^ 3 = u) :
    let W := shortCurve A B
    let x := 1 / (z ^ 2 * u)
    let y := -1 / (z ^ 3 * u)
    y ≠ W.negY x y ∧
      (let ℓ := W.slope x x y y
       let x₂ := W.addX x x ℓ
       let y₂ := W.addY x x y ℓ
       y₂ ≠ 0 ∧
         -x₂ / y₂ = 2 * z * (u * dblNx A B z u) / dblNy A B z u ∧
         (-1 / y₂) / (-x₂ / y₂) ^ 3 = (dblNy A B z u) ^ 2 / (dblNx A B z u) ^ 3) := by
  intro W x y
  have hy_ne : y ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) (mul_ne_zero (pow_ne_zero 3 hz) hu)
  have hnegY : W.negY x y = -y := by simp [W, shortCurve, Affine.negY]
  have hy_negY : y ≠ W.negY x y := by
    rw [hnegY]; intro h; exact hy_ne (mul_left_cancel₀ h2 (by linear_combination h))
  refine ⟨hy_negY, ?_⟩
  intro ℓ x₂ y₂
  have hneg2ne : (-2 : V) ≠ 0 := neg_ne_zero.mpr h2
  have h4ne : (4 : V) ≠ 0 := by
    rw [show (4 : V) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h8ne : (8 : V) ≠ 0 := by
    rw [show (8 : V) = 2 * 4 by norm_num]; exact mul_ne_zero h2 h4ne
  have hℓ : ℓ = -(3 + A * z ^ 4 * u ^ 2) / (2 * z * u) := by
    dsimp [ℓ]
    rw [Affine.slope_of_Y_ne rfl hy_negY]
    have hden1 : y - W.negY x y = 2 * y := by rw [hnegY]; ring
    rw [hden1]
    rw [div_eq_div_iff (mul_ne_zero h2 hy_ne) (mul_ne_zero (mul_ne_zero h2 hz) hu)]
    dsimp [W, shortCurve, x, y]
    field_simp [hz, hu]
    ring
  have hx₂ : x₂ = dblNx A B z u / (4 * z ^ 2 * u ^ 2) := by
    dsimp [x₂, W, shortCurve, Affine.addX]
    rw [hℓ]
    dsimp [x, dblNx]
    field_simp [hz, hu, h2, h4ne]
    linear_combination 32 * hu_eq
  have hy₂ : y₂ = -dblNy A B z u / (8 * z ^ 3 * u ^ 3) := by
    have hx₂_def : W.addX x x ℓ = x₂ := rfl
    simp only [y₂, Affine.addY, Affine.negAddY, Affine.negY, hx₂_def]
    dsimp [W, shortCurve]
    rw [hℓ, hx₂]
    dsimp [x, y, dblNy]
    field_simp [hz, hu, h2, h4ne, h8ne]
    ring
  have hy₂_ne : y₂ ≠ 0 := by
    rw [hy₂]
    exact div_ne_zero (neg_ne_zero.mpr hNy)
      (mul_ne_zero (mul_ne_zero h8ne (pow_ne_zero 3 hz)) (pow_ne_zero 3 hu))
  refine ⟨hy₂_ne, ?_, ?_⟩
  · rw [hx₂, hy₂]
    field_simp [hz, hu, h2, h4ne, h8ne, hNy]
    ring
  · rw [hx₂, hy₂]
    field_simp [hz, hu, h2, h4ne, h8ne, hNx, hNy]
    ring

def radDbl1 (A B : V) : ℝ := 1 / (100000 * (boundM A B) ^ 2)

omit [CompleteSpace V] in
lemma radDbl1_pos (A B : V) : 0 < radDbl1 A B := by
  unfold radDbl1; have := boundM_pos A B; positivity

omit [CompleteSpace V] in
lemma radDbl1_le_radU (A B : V) : radDbl1 A B ≤ radU A B := by
  unfold radDbl1 radU
  have h1 := one_le_boundM A B
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

lemma dbl_estimates {A B z : V} (hz : ‖z‖ ≤ radDbl1 A B) :
    ‖uOf A B z - 1‖ ≤ 1 / 30 ∧
      ‖dblNx A B z (uOf A B z) - 1‖ ≤ 1 / 30 ∧
      ‖dblNy A B z (uOf A B z) - 1‖ ≤ 1 / 30 := by
  have hzU : ‖z‖ ≤ radU A B := hz.trans (radDbl1_le_radU A B)
  have hz1 : ‖z‖ ≤ 1 := hzU.trans (radU_le_one A B)
  have hM1 : 1 ≤ boundM A B := one_le_boundM A B
  have hMr : (boundM A B) ^ 2 * radDbl1 A B = 1 / 100000 := by
    unfold radDbl1; have := boundM_pos A B; field_simp
  have hr_nn : 0 ≤ radDbl1 A B := (radDbl1_pos A B).le
  set u := uOf A B z
  have hu_bound : ‖u‖ ≤ 2 := (uOf_norm_bounds hzU).2
  have hu_diff : ‖u - 1‖ ≤ 128 * boundM A B * radDbl1 A B := by
    have hlip := uOf_lipschitz hzU (by rw [norm_zero]; exact (radU_pos A B).le)
    rw [uOf_zero, sub_zero] at hlip
    exact hlip.trans (by gcongr)
  have hu_30 : ‖u - 1‖ ≤ 1 / 30 := by
    calc ‖u - 1‖ ≤ 128 * boundM A B * radDbl1 A B := hu_diff
      _ ≤ 128 * ((boundM A B) ^ 2 * radDbl1 A B) := by nlinarith
      _ = 128 / 100000 := by rw [hMr]; ring
      _ ≤ 1 / 30 := by norm_num
  have hz4 : ‖z‖ ^ 4 ≤ radDbl1 A B := by
    rw [← norm_pow]; exact (pow_norm_le_of_le_one hz1 (by omega)).trans hz
  have hz6 : ‖z‖ ^ 6 ≤ radDbl1 A B := by
    rw [← norm_pow]; exact (pow_norm_le_of_le_one hz1 (by omega)).trans hz
  have hz8 : ‖z‖ ^ 8 ≤ radDbl1 A B := by
    rw [← norm_pow]; exact (pow_norm_le_of_le_one hz1 (by omega)).trans hz
  have hu2 : ‖u‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg u]
  have hu3 : ‖u‖ ^ 3 ≤ 8 := by nlinarith [norm_nonneg u, sq_nonneg ‖u‖]
  have hu4 : ‖u‖ ^ 4 ≤ 16 := by nlinarith [sq_nonneg ‖u‖]
  have hNx_eq : dblNx A B z u - 1 =
      -(2 * A * z ^ 4 * u ^ 2) - 8 * B * z ^ 6 * u ^ 3 + A ^ 2 * z ^ 8 * u ^ 4 := by
    unfold dblNx; ring
  have hNx_bound : ‖dblNx A B z u - 1‖ ≤ 96 * (boundM A B) ^ 2 * radDbl1 A B := by
    rw [hNx_eq]
    have hp1 : ‖-(2 * A * z ^ 4 * u ^ 2)‖ ≤ 2 * ‖A‖ * radDbl1 A B * 4 := by
      rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have h2le : ‖(2 : V)‖ ≤ 2 := by simpa using norm_natCast_le_self (V := V) 2
      gcongr
    have hp2 : ‖8 * B * z ^ 6 * u ^ 3‖ ≤ 8 * ‖B‖ * radDbl1 A B * 8 := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
      have h8le : ‖(8 : V)‖ ≤ 8 := by simpa using norm_natCast_le_self (V := V) 8
      gcongr
    have hp3 : ‖A ^ 2 * z ^ 8 * u ^ 4‖ ≤ ‖A‖ ^ 2 * radDbl1 A B * 16 := by
      rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
      gcongr
    calc ‖-(2 * A * z ^ 4 * u ^ 2) - 8 * B * z ^ 6 * u ^ 3 + A ^ 2 * z ^ 8 * u ^ 4‖
        ≤ ‖-(2 * A * z ^ 4 * u ^ 2) - 8 * B * z ^ 6 * u ^ 3‖ + ‖A ^ 2 * z ^ 8 * u ^ 4‖ :=
          norm_add_le _ _
      _ ≤ ‖-(2 * A * z ^ 4 * u ^ 2)‖ + ‖8 * B * z ^ 6 * u ^ 3‖ + ‖A ^ 2 * z ^ 8 * u ^ 4‖ := by
          linarith [norm_sub_le (-(2 * A * z ^ 4 * u ^ 2)) (8 * B * z ^ 6 * u ^ 3)]
      _ ≤ 2 * ‖A‖ * radDbl1 A B * 4 + 8 * ‖B‖ * radDbl1 A B * 8 + ‖A‖ ^ 2 * radDbl1 A B * 16 := by
          linarith
      _ ≤ 96 * (boundM A B) ^ 2 * radDbl1 A B := by
          unfold boundM; nlinarith [norm_nonneg A, norm_nonneg B]
  have hNx_30 : ‖dblNx A B z u - 1‖ ≤ 1 / 30 := by
    calc ‖dblNx A B z u - 1‖ ≤ 96 * ((boundM A B) ^ 2 * radDbl1 A B) := by linarith
      _ = 96 / 100000 := by rw [hMr]; ring
      _ ≤ 1 / 30 := by norm_num
  have hNy_eq : dblNy A B z u - 1 =
      -(3 * (dblNx A B z u - 1) + 4 * (u - 1) + 8 * (u - 1) ^ 2 +
        A * z ^ 4 * u ^ 2 * (dblNx A B z u - 4 * u)) := by
    unfold dblNy; ring
  have hNy_30 : ‖dblNy A B z u - 1‖ ≤ 1 / 30 := by
    rw [hNy_eq, norm_neg]
    have h3le : ‖(3 : V)‖ ≤ 3 := by simpa using norm_natCast_le_self (V := V) 3
    have h4le : ‖(4 : V)‖ ≤ 4 := by simpa using norm_natCast_le_self (V := V) 4
    have h8le : ‖(8 : V)‖ ≤ 8 := by simpa using norm_natCast_le_self (V := V) 8
    have hNx_norm : ‖dblNx A B z u‖ ≤ 2 := by linarith [(norm_sub_one_bounds hNx_30).2]
    have hlin : ‖dblNx A B z u - 4 * u‖ ≤ 10 := by
      calc ‖dblNx A B z u - 4 * u‖ ≤ ‖dblNx A B z u‖ + ‖4 * u‖ := norm_sub_le _ _
        _ = ‖dblNx A B z u‖ + ‖(4 : V)‖ * ‖u‖ := by rw [norm_mul]
        _ ≤ 2 + 4 * 2 := by nlinarith [norm_nonneg u]
        _ = 10 := by norm_num
    have hq1 : ‖3 * (dblNx A B z u - 1)‖ ≤ 3 * (96 * (boundM A B) ^ 2 * radDbl1 A B) := by
      rw [norm_mul]; gcongr
    have hq2 : ‖4 * (u - 1)‖ ≤ 4 * (128 * boundM A B * radDbl1 A B) := by
      rw [norm_mul]; gcongr
    have hq3 : ‖8 * (u - 1) ^ 2‖ ≤ 8 * (128 * boundM A B * radDbl1 A B) := by
      rw [norm_mul, norm_pow, sq]
      have hu1_le1 : ‖u - 1‖ ≤ 1 := hu_30.trans (by norm_num)
      have : ‖u - 1‖ * ‖u - 1‖ ≤ 1 * (128 * boundM A B * radDbl1 A B) := by gcongr
      nlinarith [norm_nonneg (u - 1)]
    have hq4 : ‖A * z ^ 4 * u ^ 2 * (dblNx A B z u - 4 * u)‖ ≤
        ‖A‖ * radDbl1 A B * 4 * 10 := by
      simp only [norm_mul, norm_pow]; gcongr
    have hA_le_M : ‖A‖ ≤ boundM A B := by unfold boundM; linarith [norm_nonneg B]
    have hsum_q : ‖3 * (dblNx A B z u - 1)‖ + ‖4 * (u - 1)‖ + ‖8 * (u - 1) ^ 2‖ +
        ‖A * z ^ 4 * u ^ 2 * (dblNx A B z u - 4 * u)‖ ≤ 2000 * ((boundM A B) ^ 2 * radDbl1 A B) := by
      nlinarith [norm_nonneg A]
    calc ‖3 * (dblNx A B z u - 1) + 4 * (u - 1) + 8 * (u - 1) ^ 2 +
            A * z ^ 4 * u ^ 2 * (dblNx A B z u - 4 * u)‖
        ≤ ‖3 * (dblNx A B z u - 1)‖ + ‖4 * (u - 1)‖ + ‖8 * (u - 1) ^ 2‖ +
            ‖A * z ^ 4 * u ^ 2 * (dblNx A B z u - 4 * u)‖ := by
          linarith [norm_add_le (3 * (dblNx A B z u - 1) + 4 * (u - 1) + 8 * (u - 1) ^ 2)
              (A * z ^ 4 * u ^ 2 * (dblNx A B z u - 4 * u)),
            norm_add_le (3 * (dblNx A B z u - 1) + 4 * (u - 1)) (8 * (u - 1) ^ 2),
            norm_add_le (3 * (dblNx A B z u - 1)) (4 * (u - 1))]
      _ ≤ 2000 * ((boundM A B) ^ 2 * radDbl1 A B) := hsum_q
      _ = 2000 / 100000 := by rw [hMr]; ring
      _ ≤ 1 / 30 := by norm_num
  exact ⟨hu_30, hNx_30, hNy_30⟩

def radDbl2 (A B : V) : ℝ := radDbl1 A B / 8

omit [CompleteSpace V] in
lemma radDbl2_pos (A B : V) : 0 < radDbl2 A B := by
  unfold radDbl2; have := radDbl1_pos A B; positivity

lemma two_nsmul_ptOf [CharZero V] {A B : V} [(shortCurve A B).IsElliptic] {z : V}
    (hz : ‖z‖ ≤ radDbl2 A B) :
    2 • ptOf A B z = ptOf A B (dblZ A B z) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [dblZ, ptOf_zero]
  have hz1 : ‖z‖ ≤ radDbl1 A B := hz.trans (by unfold radDbl2; linarith [radDbl1_pos A B])
  have hzU : ‖z‖ ≤ radU A B := hz1.trans (radDbl1_le_radU A B)
  obtain ⟨hu20, hNx20, hNy20⟩ := dbl_estimates hz1
  set u := uOf A B z
  have hu_ne : u ≠ 0 := uOf_ne_zero hzU
  have hNx_pos : 0 < ‖dblNx A B z u‖ := by linarith [(norm_sub_one_bounds hNx20).1]
  have hNy_pos : 0 < ‖dblNy A B z u‖ := by linarith [(norm_sub_one_bounds hNy20).1]
  have hNx_ne : dblNx A B z u ≠ 0 := norm_ne_zero_iff.mp hNx_pos.ne'
  have hNy_ne : dblNy A B z u ≠ 0 := norm_ne_zero_iff.mp hNy_pos.ne'
  have h2ne : (2 : V) ≠ 0 := two_ne_zero
  obtain ⟨hy_negY, hy₂_ne, hz₂_eq, hu₂_eq⟩ :=
    dbl_algebra hz0 hu_ne hNx_ne hNy_ne h2ne (uOf_spec hzU).2
  have hdblZ_bound : ‖dblZ A B z‖ ≤ radU A B := by
    unfold dblZ
    rw [norm_div, norm_mul, norm_mul, norm_mul]
    have h2le : ‖(2 : V)‖ ≤ 2 := by simpa using norm_natCast_le_self (V := V) 2
    have hr2_nn : 0 ≤ radDbl2 A B := (radDbl2_pos A B).le
    have hu_hi : ‖u‖ ≤ 31 / 30 := by linarith [(norm_sub_one_bounds hu20).2]
    have hNx_hi : ‖dblNx A B z u‖ ≤ 31 / 30 := by linarith [(norm_sub_one_bounds hNx20).2]
    have hNy_lo : 29 / 30 ≤ ‖dblNy A B z u‖ := by linarith [(norm_sub_one_bounds hNy20).1]
    rw [div_le_iff₀ hNy_pos]
    have h1 : ‖(2 : V)‖ * ‖z‖ * (‖u‖ * ‖dblNx A B z u‖) ≤ 2 * radDbl2 A B * ((31 / 30) * (31 / 30)) := by
      gcongr
    have h2 : radDbl2 A B = radDbl1 A B / 8 := rfl
    have h3 := radDbl1_le_radU A B
    nlinarith [radDbl1_pos A B]
  have hpz : ptOf A B z = Affine.Point.some (1 / (z ^ 2 * u)) (-1 / (z ^ 3 * u))
      ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (shortCurve A B).isUnit_Δ.ne_zero).mp (by
        have hu_eq := (uOf_spec hzU).2
        rw [Affine.equation_iff]; dsimp [shortCurve]; field_simp [hz0, hu_ne]; linear_combination -hu_eq)) := by
    unfold ptOf
    have hcond : ¬ (z = 0 ∨ ¬ (‖z‖ ≤ radU A B)) := fun h ↦ h.elim hz0 (fun hn ↦ hn hzU)
    rw [dif_neg hcond]
  rw [hpz, two_nsmul, Affine.Point.add_self_of_Y_ne hy_negY]
  exact (ptOf_of_coords _ hy₂_ne (by rw [hz₂_eq]; exact hdblZ_bound) (by
    rw [hu₂_eq]; exact sq_div_cube_near_one hNx20 hNy20)).trans (by rw [hz₂_eq]; rfl)

def HasBoundedLip (S : Set V) (f : V → V) : Prop :=
  ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ (∀ z ∈ S, ‖f z‖ ≤ M) ∧
    ∀ z₁ ∈ S, ∀ z₂ ∈ S, ‖f z₁ - f z₂‖ ≤ L * ‖z₁ - z₂‖

omit [CompleteSpace V] in
lemma HasBoundedLip.const (S : Set V) (c : V) : HasBoundedLip S (fun _ ↦ c) :=
  ⟨‖c‖, 0, norm_nonneg c, le_rfl, fun _ _ ↦ le_rfl, fun _ _ _ _ ↦ by simp⟩

omit [CompleteSpace V] in
lemma HasBoundedLip.id_of_le (S : Set V) {R : ℝ} (hR : 0 ≤ R) (hS : ∀ z ∈ S, ‖z‖ ≤ R) :
    HasBoundedLip S (fun z ↦ z) :=
  ⟨R, 1, hR, zero_le_one, hS, fun _ _ _ _ ↦ by simp⟩

omit [CompleteSpace V] in
lemma HasBoundedLip.add {S : Set V} {f g : V → V}
    (hf : HasBoundedLip S f) (hg : HasBoundedLip S g) :
    HasBoundedLip S (fun z ↦ f z + g z) := by
  obtain ⟨Mf, Lf, hMf, hLf, hbf, hlf⟩ := hf
  obtain ⟨Mg, Lg, hMg, hLg, hbg, hlg⟩ := hg
  refine ⟨Mf + Mg, Lf + Lg, by positivity, by positivity,
    fun z hz ↦ (norm_add_le _ _).trans (add_le_add (hbf z hz) (hbg z hz)),
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  calc ‖(f z₁ + g z₁) - (f z₂ + g z₂)‖
      = ‖(f z₁ - f z₂) + (g z₁ - g z₂)‖ := by ring_nf
    _ ≤ ‖f z₁ - f z₂‖ + ‖g z₁ - g z₂‖ := norm_add_le _ _
    _ ≤ Lf * ‖z₁ - z₂‖ + Lg * ‖z₁ - z₂‖ := add_le_add (hlf z₁ hz₁ z₂ hz₂) (hlg z₁ hz₁ z₂ hz₂)
    _ = (Lf + Lg) * ‖z₁ - z₂‖ := by ring

omit [CompleteSpace V] in
lemma HasBoundedLip.neg {S : Set V} {f : V → V} (hf : HasBoundedLip S f) :
    HasBoundedLip S (fun z ↦ -f z) := by
  obtain ⟨Mf, Lf, hMf, hLf, hbf, hlf⟩ := hf
  refine ⟨Mf, Lf, hMf, hLf, fun z hz ↦ by rw [norm_neg]; exact hbf z hz,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  calc ‖(-f z₁) - (-f z₂)‖ = ‖-(f z₁ - f z₂)‖ := by ring_nf
    _ = ‖f z₁ - f z₂‖ := norm_neg _
    _ ≤ Lf * ‖z₁ - z₂‖ := hlf z₁ hz₁ z₂ hz₂

omit [CompleteSpace V] in
lemma HasBoundedLip.sub {S : Set V} {f g : V → V}
    (hf : HasBoundedLip S f) (hg : HasBoundedLip S g) :
    HasBoundedLip S (fun z ↦ f z - g z) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

omit [CompleteSpace V] in
lemma HasBoundedLip.mul {S : Set V} {f g : V → V}
    (hf : HasBoundedLip S f) (hg : HasBoundedLip S g) :
    HasBoundedLip S (fun z ↦ f z * g z) := by
  obtain ⟨Mf, Lf, hMf, hLf, hbf, hlf⟩ := hf
  obtain ⟨Mg, Lg, hMg, hLg, hbg, hlg⟩ := hg
  refine ⟨Mf * Mg, Lf * Mg + Mf * Lg, by positivity, by positivity,
    fun z hz ↦ by rw [norm_mul]; exact mul_le_mul (hbf z hz) (hbg z hz) (norm_nonneg _) hMf,
    fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have heq : f z₁ * g z₁ - f z₂ * g z₂ = (f z₁ - f z₂) * g z₂ + f z₁ * (g z₁ - g z₂) := by ring
  calc ‖f z₁ * g z₁ - f z₂ * g z₂‖
      ≤ ‖(f z₁ - f z₂) * g z₂‖ + ‖f z₁ * (g z₁ - g z₂)‖ := by rw [heq]; exact norm_add_le _ _
    _ = ‖f z₁ - f z₂‖ * ‖g z₂‖ + ‖f z₁‖ * ‖g z₁ - g z₂‖ := by rw [norm_mul, norm_mul]
    _ ≤ (Lf * ‖z₁ - z₂‖) * Mg + Mf * (Lg * ‖z₁ - z₂‖) :=
        add_le_add (mul_le_mul (hlf z₁ hz₁ z₂ hz₂) (hbg z₂ hz₂) (norm_nonneg _) (by positivity))
          (mul_le_mul (hbf z₁ hz₁) (hlg z₁ hz₁ z₂ hz₂) (norm_nonneg _) hMf)
    _ = (Lf * Mg + Mf * Lg) * ‖z₁ - z₂‖ := by ring

omit [CompleteSpace V] in
lemma HasBoundedLip.pow {S : Set V} {f : V → V} (hf : HasBoundedLip S f) :
    ∀ k : ℕ, HasBoundedLip S (fun z ↦ (f z) ^ k)
  | 0 => by simpa using HasBoundedLip.const S (1 : V)
  | k + 1 => by simpa [pow_succ] using (hf.pow k).mul hf

omit [CompleteSpace V] in
lemma HasBoundedLip.div_of_half_le {S : Set V} {f g : V → V}
    (hf : HasBoundedLip S f) (hg : HasBoundedLip S g)
    (hlo : ∀ z ∈ S, (1 / 2 : ℝ) ≤ ‖g z‖) :
    HasBoundedLip S (fun z ↦ f z / g z) := by
  obtain ⟨Mf, Lf, hMf, hLf, hbf, hlf⟩ := hf
  obtain ⟨Mg, Lg, hMg, hLg, hbg, hlg⟩ := hg
  refine ⟨2 * Mf, 2 * Lf + 4 * Mf * Lg, by positivity, by positivity,
    fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  · have hg_pos : 0 < ‖g z‖ := lt_of_lt_of_le (by norm_num) (hlo z hz)
    rw [norm_div, div_le_iff₀ hg_pos]
    have := hbf z hz
    have := hlo z hz
    nlinarith
  · have hg1_pos : 0 < ‖g z₁‖ := lt_of_lt_of_le (by norm_num) (hlo z₁ hz₁)
    have hg2_pos : 0 < ‖g z₂‖ := lt_of_lt_of_le (by norm_num) (hlo z₂ hz₂)
    have hg1_ne : g z₁ ≠ 0 := norm_ne_zero_iff.mp hg1_pos.ne'
    have hg2_ne : g z₂ ≠ 0 := norm_ne_zero_iff.mp hg2_pos.ne'
    have heq : f z₁ / g z₁ - f z₂ / g z₂ =
        (f z₁ - f z₂) / g z₂ + f z₁ * (g z₂ - g z₁) / (g z₁ * g z₂) := by
      field_simp [hg1_ne, hg2_ne]; ring
    have hp1 : ‖(f z₁ - f z₂) / g z₂‖ ≤ 2 * (Lf * ‖z₁ - z₂‖) := by
      rw [norm_div, div_le_iff₀ hg2_pos]
      have h1 := hlf z₁ hz₁ z₂ hz₂
      have h2 := hlo z₂ hz₂
      nlinarith [norm_nonneg (f z₁ - f z₂)]
    have hp2 : ‖f z₁ * (g z₂ - g z₁) / (g z₁ * g z₂)‖ ≤ 4 * Mf * (Lg * ‖z₁ - z₂‖) := by
      rw [norm_div, norm_mul, norm_mul, div_le_iff₀ (mul_pos hg1_pos hg2_pos)]
      have h1 := hbf z₁ hz₁
      have h2 : ‖g z₂ - g z₁‖ ≤ Lg * ‖z₁ - z₂‖ := by
        rw [norm_sub_rev]; exact hlg z₁ hz₁ z₂ hz₂
      have h3 : (1 / 4 : ℝ) ≤ ‖g z₁‖ * ‖g z₂‖ := by
        have := hlo z₁ hz₁; have := hlo z₂ hz₂; nlinarith
      have h4g : (1 : ℝ) ≤ 4 * (‖g z₁‖ * ‖g z₂‖) := by linarith
      have hprod : ‖f z₁‖ * ‖g z₂ - g z₁‖ ≤ Mf * (Lg * ‖z₁ - z₂‖) :=
        mul_le_mul h1 h2 (norm_nonneg _) hMf
      have hmul4 : Mf * (Lg * ‖z₁ - z₂‖) * 1 ≤
          Mf * (Lg * ‖z₁ - z₂‖) * (4 * (‖g z₁‖ * ‖g z₂‖)) :=
        mul_le_mul_of_nonneg_left h4g (by positivity)
      linarith
    calc ‖f z₁ / g z₁ - f z₂ / g z₂‖
        ≤ ‖(f z₁ - f z₂) / g z₂‖ + ‖f z₁ * (g z₂ - g z₁) / (g z₁ * g z₂)‖ := by
          rw [heq]; exact norm_add_le _ _
      _ ≤ 2 * (Lf * ‖z₁ - z₂‖) + 4 * Mf * (Lg * ‖z₁ - z₂‖) := add_le_add hp1 hp2
      _ = (2 * Lf + 4 * Mf * Lg) * ‖z₁ - z₂‖ := by ring

def dblH (A B z : V) : V :=
  (uOf A B z * dblNx A B z (uOf A B z) - dblNy A B z (uOf A B z)) / dblNy A B z (uOf A B z)

lemma dblH_zero (A B : V) : dblH A B 0 = 0 := by
  have hnum0 : uOf A B 0 * dblNx A B 0 (uOf A B 0) - dblNy A B 0 (uOf A B 0) = 0 := by
    rw [uOf_zero]; simp [dblNy, dblNx]; ring
  unfold dblH
  rw [hnum0, zero_div]

lemma hasBoundedLip_dblH (A B : V) :
    HasBoundedLip {z : V | ‖z‖ ≤ radDbl2 A B} (dblH A B) := by
  set S : Set V := {z : V | ‖z‖ ≤ radDbl2 A B}
  have hS_rad1 : ∀ z ∈ S, ‖z‖ ≤ radDbl1 A B := fun z hz ↦
    hz.trans (by unfold radDbl2; linarith [radDbl1_pos A B])
  have hS_radU : ∀ z ∈ S, ‖z‖ ≤ radU A B := fun z hz ↦
    (hS_rad1 z hz).trans (radDbl1_le_radU A B)
  have hz_lip : HasBoundedLip S (fun z ↦ z) :=
    HasBoundedLip.id_of_le S zero_le_one (fun z hz ↦ (hS_radU z hz).trans (radU_le_one A B))
  have hu_lip : HasBoundedLip S (uOf A B) :=
    ⟨2, 128 * boundM A B, by norm_num, by have := boundM_pos A B; positivity,
      fun z hz ↦ (uOf_norm_bounds (hS_radU z hz)).2,
      fun z₁ hz₁ z₂ hz₂ ↦ uOf_lipschitz (hS_radU z₁ hz₁) (hS_radU z₂ hz₂)⟩
  have hNx_lip : HasBoundedLip S (fun z ↦ dblNx A B z (uOf A B z)) := by
    unfold dblNx
    exact (((HasBoundedLip.const S 1).sub
        (((HasBoundedLip.const S (2 * A)).mul (hz_lip.pow 4)).mul (hu_lip.pow 2))).sub
        (((HasBoundedLip.const S (8 * B)).mul (hz_lip.pow 6)).mul (hu_lip.pow 3))).add
        (((HasBoundedLip.const S (A ^ 2)).mul (hz_lip.pow 8)).mul (hu_lip.pow 4))
  have hNy_lip : HasBoundedLip S (fun z ↦ dblNy A B z (uOf A B z)) := by
    unfold dblNy
    exact ((((HasBoundedLip.const S 3).add
        (((HasBoundedLip.const S A).mul (hz_lip.pow 4)).mul (hu_lip.pow 2))).mul
        (hNx_lip.sub ((HasBoundedLip.const S 4).mul hu_lip))).add
        ((HasBoundedLip.const S 8).mul (hu_lip.pow 2))).neg
  refine HasBoundedLip.div_of_half_le ((hu_lip.mul hNx_lip).sub hNy_lip) hNy_lip ?_
  intro z hz
  have hNy30 := (dbl_estimates (hS_rad1 z hz)).2.2
  linarith [(norm_sub_one_bounds hNy30).1]

lemma dblZ_surj_step [CharZero V] (A B : V) [(shortCurve A B).IsElliptic] :
    ∃ r₃ : ℝ, 0 < r₃ ∧ r₃ ≤ radDbl2 A B ∧
      ∀ r : ℝ, 0 < r → r ≤ r₃ →
        ∀ w : V, ‖w‖ ≤ ‖(2 : V)‖ * r / 2 →
          ∃ z : V, ‖z‖ ≤ r ∧ 2 • ptOf A B z = ptOf A B w := by
  have h2ne : (2 : V) ≠ 0 := two_ne_zero
  have h2pos : 0 < ‖(2 : V)‖ := norm_pos_iff.mpr h2ne
  obtain ⟨_, LH, _, hLH_nn, _, hLH⟩ := hasBoundedLip_dblH A B
  set L₁ : ℝ := LH + 1
  have hL₁_pos : 0 < L₁ := by linarith
  set r₃ : ℝ := min (radDbl2 A B) (1 / (4 * L₁))
  have hr₃_pos : 0 < r₃ := lt_min (radDbl2_pos A B) (by positivity)
  refine ⟨r₃, hr₃_pos, min_le_left _ _, fun r hr_pos hr_le w hw ↦ ?_⟩
  have hr_rad2 : r ≤ radDbl2 A B := hr_le.trans (min_le_left _ _)
  have hr_L : r ≤ 1 / (4 * L₁) := hr_le.trans (min_le_right _ _)
  have hLr : L₁ * r ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * L₁)).mp hr_L
    linarith
  have hH_bound : ∀ z : V, ‖z‖ ≤ r → ‖dblH A B z‖ ≤ L₁ * r := by
    intro z hz
    have hzS : z ∈ {x : V | ‖x‖ ≤ radDbl2 A B} := hz.trans hr_rad2
    have h0S : (0 : V) ∈ {x : V | ‖x‖ ≤ radDbl2 A B} := by
      simp [(radDbl2_pos A B).le]
    calc ‖dblH A B z‖ = ‖dblH A B z - dblH A B 0‖ := by rw [dblH_zero, sub_zero]
      _ ≤ LH * ‖z - 0‖ := hLH z hzS 0 h0S
      _ ≤ L₁ * ‖z‖ := by rw [sub_zero]; nlinarith [norm_nonneg z]
      _ ≤ L₁ * r := by gcongr
  obtain ⟨z, ⟨hz_ball, hfz⟩, _⟩ := existsUnique_fixed_closedBall (0 : V) hr_pos.le
    (fun z ↦ w / 2 - z * dblH A B z)
    (fun z hz ↦ by
      simp only [sub_zero] at hz ⊢
      have hw2 : ‖w / 2‖ ≤ r / 2 := by
        rw [norm_div, div_le_iff₀ h2pos]; linarith
      have hzH : ‖z * dblH A B z‖ ≤ r * (1 / 4) := by
        rw [norm_mul]
        exact mul_le_mul hz ((hH_bound z hz).trans hLr) (norm_nonneg _) hr_pos.le
      calc ‖w / 2 - z * dblH A B z‖ ≤ ‖w / 2‖ + ‖z * dblH A B z‖ := norm_sub_le _ _
        _ ≤ r / 2 + r * (1 / 4) := add_le_add hw2 hzH
        _ ≤ r := by linarith)
    (fun z₁ z₂ hz₁ hz₂ ↦ by
      simp only [sub_zero] at hz₁ hz₂
      have heq : (w / 2 - z₁ * dblH A B z₁) - (w / 2 - z₂ * dblH A B z₂) =
          -((z₁ - z₂) * dblH A B z₁ + z₂ * (dblH A B z₁ - dblH A B z₂)) := by ring
      rw [heq, norm_neg]
      have hp1 : ‖(z₁ - z₂) * dblH A B z₁‖ ≤ ‖z₁ - z₂‖ * (L₁ * r) := by
        rw [norm_mul]; gcongr; exact hH_bound z₁ hz₁
      have hp2 : ‖z₂ * (dblH A B z₁ - dblH A B z₂)‖ ≤ r * (L₁ * ‖z₁ - z₂‖) := by
        rw [norm_mul]
        have hlip12 : ‖dblH A B z₁ - dblH A B z₂‖ ≤ L₁ * ‖z₁ - z₂‖ :=
          (hLH z₁ (hz₁.trans hr_rad2) z₂ (hz₂.trans hr_rad2)).trans
            (by nlinarith [norm_nonneg (z₁ - z₂)])
        exact mul_le_mul hz₂ hlip12 (norm_nonneg _) hr_pos.le
      calc ‖(z₁ - z₂) * dblH A B z₁ + z₂ * (dblH A B z₁ - dblH A B z₂)‖
          ≤ ‖(z₁ - z₂) * dblH A B z₁‖ + ‖z₂ * (dblH A B z₁ - dblH A B z₂)‖ := norm_add_le _ _
        _ ≤ ‖z₁ - z₂‖ * (L₁ * r) + r * (L₁ * ‖z₁ - z₂‖) := add_le_add hp1 hp2
        _ = (2 * (L₁ * r)) * ‖z₁ - z₂‖ := by ring
        _ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by nlinarith [norm_nonneg (z₁ - z₂)])
  simp only [sub_zero] at hz_ball
  have hz_rad2 : ‖z‖ ≤ radDbl2 A B := hz_ball.trans hr_rad2
  have hz_rad1 : ‖z‖ ≤ radDbl1 A B :=
    hz_rad2.trans (by unfold radDbl2; linarith [radDbl1_pos A B])
  have hNy_ne : dblNy A B z (uOf A B z) ≠ 0 := by
    have hNy30 := (dbl_estimates hz_rad1).2.2
    have hpos : 0 < ‖dblNy A B z (uOf A B z)‖ := by linarith [(norm_sub_one_bounds hNy30).1]
    exact norm_ne_zero_iff.mp hpos.ne'
  have hdblZ_eq : dblZ A B z = w := by
    have h1 : 2 * z + 2 * (z * dblH A B z) = w := by
      have := congrArg (fun x ↦ 2 * x) hfz
      rw [mul_sub, mul_div_cancel₀ _ h2ne] at this
      linear_combination -this
    unfold dblZ dblH at *
    field_simp [hNy_ne] at h1 ⊢
    linear_combination h1
  refine ⟨z, hz_ball, ?_⟩
  rw [two_nsmul_ptOf hz_rad2, hdblZ_eq]

lemma exists_two_pow_nsmul_ptOf [CharZero V] (A B : V) [(shortCurve A B).IsElliptic] :
    ∀ n : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ w : V, ‖w‖ ≤ η →
      ∃ U : (shortCurve A B).Point, 2 ^ n • U = ptOf A B w
  | 0 => ⟨radU A B, radU_pos A B, fun w _ ↦ ⟨ptOf A B w, by simp⟩⟩
  | n + 1 => by
    obtain ⟨η_n, hη_pos, hη⟩ := exists_two_pow_nsmul_ptOf A B n
    obtain ⟨r₃, hr₃_pos, _, hstep⟩ := dblZ_surj_step A B
    have h2pos : 0 < ‖(2 : V)‖ := norm_pos_iff.mpr two_ne_zero
    set r := min r₃ η_n
    have hr_pos : 0 < r := lt_min hr₃_pos hη_pos
    refine ⟨‖(2 : V)‖ * r / 2, by positivity, fun w hw ↦ ?_⟩
    obtain ⟨z, hz_r, h2z⟩ := hstep r hr_pos (min_le_left _ _) w hw
    obtain ⟨U, hU⟩ := hη z (hz_r.trans (min_le_right _ _))
    refine ⟨U, ?_⟩
    rw [pow_succ', mul_smul, hU, h2z]

end ShortFormalHalving

section VariableChangeEquiv

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : VariableChange F)

lemma variableChange_negY' (x y : F) :
    W.toAffine.negY ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      = (C.u : F) ^ 3 * (C • W).toAffine.negY x y + (C.u : F) ^ 2 * C.s * x + C.t := by
  simp [Affine.negY, variableChange_a₁, variableChange_a₃]
  field

lemma variableChange_negY_ne' {x₁ x₂ y₁ y₂ : F}
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    ¬((C.u : F) ^ 2 * x₁ + C.r = (C.u : F) ^ 2 * x₂ + C.r ∧
      (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t = W.toAffine.negY
        ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  intro ⟨hX, hY⟩
  have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination hX)
  subst hx
  rw [variableChange_negY'] at hY
  exact hxy ⟨rfl, mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination hY)⟩

lemma variableChange_addX' (x₁ x₂ ℓ : F) :
    W.toAffine.addX ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 2 * (C • W).toAffine.addX x₁ x₂ ℓ + C.r := by
  simp [Affine.addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_negAddY' (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.negAddY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.negAddY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp [Affine.negAddY, Affine.addX, variableChange_a₁, variableChange_a₂]
  field

lemma variableChange_addY' (x₁ x₂ y₁ ℓ : F) :
    W.toAffine.addY ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) ((C.u : F) * ℓ + C.s)
      = (C.u : F) ^ 3 * (C • W).toAffine.addY x₁ x₂ y₁ ℓ
        + (C.u : F) ^ 2 * C.s * (C • W).toAffine.addX x₁ x₂ ℓ + C.t := by
  simp only [Affine.addY, variableChange_negAddY', variableChange_addX', variableChange_negY']

lemma variableChange_slope' {x₁ x₂ y₁ y₂ : F}
    (h₁ : (C • W).toAffine.Equation x₁ y₁) (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope ((C.u : F) ^ 2 * x₁ + C.r) ((C.u : F) ^ 2 * x₂ + C.r)
        ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t)
        ((C.u : F) ^ 3 * y₂ + (C.u : F) ^ 2 * C.s * x₂ + C.t)
      = (C.u : F) * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rcases eq_or_ne x₁ x₂ with rfl | hx
  · have hy : y₁ ≠ (C • W).toAffine.negY x₁ y₂ := fun h ↦ hxy ⟨rfl, h⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hΦy : (C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t
        ≠ W.toAffine.negY ((C.u : F) ^ 2 * x₁ + C.r)
            ((C.u : F) ^ 3 * y₁ + (C.u : F) ^ 2 * C.s * x₁ + C.t) := by
      rw [variableChange_negY']
      exact fun h ↦ hy (mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h))
    rw [W.toAffine.slope_of_Y_ne rfl hΦy, (C • W).toAffine.slope_of_Y_ne rfl hy,
      ← mul_div_assoc, div_add' _ _ _ (sub_ne_zero.mpr hy),
      div_eq_div_iff (sub_ne_zero.mpr hΦy) (sub_ne_zero.mpr hy)]
    simp [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄]
    field
  · have hΦx : (C.u : F) ^ 2 * x₁ + C.r ≠ (C.u : F) ^ 2 * x₂ + C.r := by
      simpa [mul_right_inj' (pow_ne_zero 2 hu)] using hx
    rw [W.toAffine.slope_of_X_ne hΦx, (C • W).toAffine.slope_of_X_ne hx]
    have h1 := sub_ne_zero.mpr hΦx
    have h2 := sub_ne_zero.mpr hx
    field

lemma variableChange_equation' (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
        ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  simp only [Affine.equation_iff', variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp [hu]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> linear_combination h

def ptEquivOfEq {V₁ V₂ : WeierstrassCurve F} (h : V₁ = V₂) :
    V₁.toAffine.Point ≃+ V₂.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma ptEquivOfEq_some {V₁ V₂ : WeierstrassCurve F} (h : V₁ = V₂) {x y : F}
    (hns : V₁.toAffine.Nonsingular x y) :
    ptEquivOfEq h (.some x y hns) = .some x y (h ▸ hns) := by
  subst h; rfl

def mapVariableChangeFun' [W.IsElliptic] : (C • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t)
      ((Affine.equation_iff_nonsingular_of_Δ_ne_zero W.isUnit_Δ.ne_zero).mp
        ((variableChange_equation' W C x y).mpr
          ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (C • W).isUnit_Δ.ne_zero).mpr h)))

lemma mapVariableChangeFun'_injective [W.IsElliptic] :
    Function.Injective (mapVariableChangeFun' W C) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [mapVariableChangeFun'] at h
  · simp [mapVariableChangeFun'] at h
  · simp only [mapVariableChangeFun', Affine.Point.some.injEq] at h
    have hx : x₁ = x₂ := mul_left_cancel₀ (pow_ne_zero 2 hu) (by linear_combination h.1)
    subst hx
    have hy : y₁ = y₂ := mul_left_cancel₀ (pow_ne_zero 3 hu) (by linear_combination h.2)
    subst hy
    rfl

def mapVariableChangeHom [W.IsElliptic] : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := mapVariableChangeFun' W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    have e₁ : (C • W).toAffine.Equation x₁ y₁ :=
      (Affine.equation_iff_nonsingular_of_Δ_ne_zero (C • W).isUnit_Δ.ne_zero).mpr h₁
    have e₂ : (C • W).toAffine.Equation x₂ y₂ :=
      (Affine.equation_iff_nonsingular_of_Δ_ne_zero (C • W).isUnit_Δ.ne_zero).mpr h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      change (0 : W.toAffine.Point) = mapVariableChangeFun' W C (.some x₁ y₁ h₁) +
        mapVariableChangeFun' W C (.some x₂ y₂ h₂)
      dsimp [mapVariableChangeFun']
      refine (Affine.Point.add_of_Y_eq ?_ ?_).symm
      · rw [hxy.1]
      · rw [variableChange_negY', hxy.2, hxy.1]
    · rw [Affine.Point.add_some hxy]
      change mapVariableChangeFun' W C _ = mapVariableChangeFun' W C (.some x₁ y₁ h₁) +
        mapVariableChangeFun' W C (.some x₂ y₂ h₂)
      dsimp [mapVariableChangeFun']
      rw [Affine.Point.add_some (variableChange_negY_ne' W C hxy)]
      simp only [Affine.Point.some.injEq, variableChange_slope' W C e₁ e₂ hxy,
        variableChange_addX', variableChange_addY']
      exact ⟨rfl, rfl⟩

def equivVariableChange' [W.IsElliptic] : (C • W).toAffine.Point ≃+ W.toAffine.Point :=
  have hright : ∀ P, mapVariableChangeFun' W C
      (mapVariableChangeFun' (C • W) C⁻¹ (ptEquivOfEq (inv_smul_smul C W).symm P)) = P := by
    have hu : (C.u : F) ≠ 0 := C.u.ne_zero
    rintro (_ | ⟨X, Y, h⟩)
    · change mapVariableChangeFun' W C (mapVariableChangeFun' (C • W) C⁻¹ (ptEquivOfEq _ 0)) = 0
      rw [map_zero]; rfl
    · rw [ptEquivOfEq_some]
      dsimp [mapVariableChangeFun']
      simp only [Affine.Point.some.injEq, VariableChange.inv_def, Units.val_inv_eq_inv_val]
      constructor <;> (field_simp [hu]; ring)
  { toFun := mapVariableChangeFun' W C
    invFun := fun P ↦ mapVariableChangeFun' (C • W) C⁻¹ (ptEquivOfEq (inv_smul_smul C W).symm P)
    left_inv := Function.RightInverse.leftInverse_of_injective hright
      (mapVariableChangeFun'_injective W C)
    right_inv := hright
    map_add' := (mapVariableChangeHom W C).map_add' }

end VariableChangeEquiv

section LocalApproximationAndLift

lemma cubic_vieta {Ω : Type*} [Field Ω] [IsAlgClosed Ω] (c₂ c₁ c₀ : Ω) :
    ∃ e₁ e₂ e₃ : Ω, c₂ = -(e₁ + e₂ + e₃) ∧ c₁ = e₁ * e₂ + e₁ * e₃ + e₂ * e₃ ∧
      c₀ = -(e₁ * e₂ * e₃) := by
  obtain ⟨e₁, h₁⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₁ * Polynomial.X + Polynomial.C c₀)
    (by rw [Polynomial.degree_cubic one_ne_zero]; norm_num)
  obtain ⟨e₂, h₂⟩ := IsAlgClosed.exists_root
    (Polynomial.C (1 : Ω) * Polynomial.X ^ 2 + Polynomial.C (c₂ + e₁) * Polynomial.X +
      Polynomial.C (c₁ + e₁ * c₂ + e₁ ^ 2))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; norm_num)
  simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] at h₁ h₂
  refine ⟨e₁, e₂, -c₂ - e₁ - e₂, by ring, ?_, ?_⟩
  · linear_combination h₂
  · linear_combination h₁ - e₁ * h₂

lemma cubic_eq_iff {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) (h2 : (2 : Ω) ≠ 0) (x y : Ω) :
    W.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * ((x - e₁) * (x - e₂) * (x - e₃)) := by
  have h4 : (4 : Ω) ≠ 0 := by rw [show (4 : Ω) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb2 hb4 hb6
  rw [Affine.equation_iff]
  constructor
  · intro h; linear_combination 4 * h + x ^ 2 * hb2 + 2 * x * hb4 + hb6
  · intro h; apply mul_left_cancel₀ h4; linear_combination h - x ^ 2 * hb2 - 2 * x * hb4 - hb6

lemma cubic_Δ_eq {Ω : Type*} [Field Ω] {W : Affine Ω} {e₁ e₂ e₃ : Ω}
    (hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃)) (hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃))
    (hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃)) :
    W.Δ = 16 * ((e₁ - e₂) * (e₁ - e₃) * (e₂ - e₃)) ^ 2 := by
  have h8 := W.b_relation
  rw [WeierstrassCurve.Δ, hb2, hb4, hb6] at *
  linear_combination (-4 * (e₁ + e₂ + e₃) ^ 2) * h8

lemma algClosed_exists_half {Ω : Type*} [Field Ω] [IsAlgClosed Ω] {W : Affine Ω} [W.IsElliptic]
    (h2 : (2 : Ω) ≠ 0) (P : W.Point) : ∃ Q : W.Point, 2 • Q = P := by
  have h4 : (4 : Ω) ≠ 0 := by rw [show (4 : Ω) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := cubic_vieta (W.b₂ / 4) (W.b₄ / 2) (W.b₆ / 4)
  rw [div_eq_iff h4] at h₂ h₀
  rw [div_eq_iff h2] at h₁
  have hb2 : W.b₂ = -4 * (e₁ + e₂ + e₃) := by linear_combination h₂
  have hb4 : W.b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by linear_combination h₁
  have hb6 : W.b₆ = -4 * (e₁ * e₂ * e₃) := by linear_combination h₀
  have hΔ : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have h12 : e₁ ≠ e₂ := by rintro rfl; apply hΔ; rw [cubic_Δ_eq hb2 hb4 hb6]; ring
  have h13 : e₁ ≠ e₃ := by rintro rfl; apply hΔ; rw [cubic_Δ_eq hb2 hb4 hb6]; ring
  have h23 : e₂ ≠ e₃ := by rintro rfl; apply hΔ; rw [cubic_Δ_eq hb2 hb4 hb6]; ring
  cases P with
  | zero => exact ⟨0, smul_zero 2⟩
  | some x y h =>
    obtain ⟨s₁, hs₁⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₁) two_pos
    obtain ⟨s₂, hs₂⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₂) two_pos
    obtain ⟨s₃, hs₃⟩ := IsAlgClosed.exists_pow_nat_eq (x - e₃) two_pos
    have heq := (cubic_eq_iff hb2 hb4 hb6 h2 x y).mp ((Affine.nonsingular_iff x y).mp h).1
    have hsq : (2 * y + W.a₁ * x + W.a₃) ^ 2 = (2 * (s₁ * s₂ * s₃)) ^ 2 := by
      rw [heq, ← hs₁, ← hs₂, ← hs₃]; ring
    suffices hbuild : ∀ (t₁ t₂ t₃ : Ω), t₁ ^ 2 = x - e₁ → t₂ ^ 2 = x - e₂ → t₃ ^ 2 = x - e₃ →
        2 * y + W.a₁ * x + W.a₃ = 2 * (t₁ * t₂ * t₃) → ∃ Q : W.Point, 2 • Q = .some x y h by
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsq with hy | hy
      · exact hbuild s₁ s₂ s₃ hs₁ hs₂ hs₃ hy
      · exact hbuild (-s₁) s₂ s₃ (by rw [neg_sq, hs₁]) hs₂ hs₃ (by rw [hy]; ring)
    intro t₁ t₂ t₃ ht₁ ht₂ ht₃ hy
    have heqiff := cubic_eq_iff hb2 hb4 hb6 h2
    have he1 : e₁ = x - t₁ ^ 2 := by linear_combination ht₁
    have he2 : e₂ = x - t₂ ^ 2 := by linear_combination ht₂
    have he3 : e₃ = x - t₃ ^ 2 := by linear_combination ht₃
    obtain ⟨α, hα⟩ : ∃ α, W.a₁ = 2 * α := ⟨W.a₁ / 2, by field_simp [h2]⟩
    obtain ⟨β, hβ⟩ : ∃ β, W.a₃ = 2 * β := ⟨W.a₃ / 2, by field_simp [h2]⟩
    have hb2' := hb2; have hb4' := hb4
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄] at hb2' hb4'
    rw [hα, he1, he2, he3] at hb2'
    rw [hα, hβ, he1, he2, he3] at hb4'
    have ha2 : W.a₂ = -(x - t₁ ^ 2 + (x - t₂ ^ 2) + (x - t₃ ^ 2)) - α ^ 2 :=
      mul_left_cancel₀ h4 (by linear_combination hb2')
    have ha4 : W.a₄ = (x - t₁ ^ 2) * (x - t₂ ^ 2) + (x - t₁ ^ 2) * (x - t₃ ^ 2) +
        (x - t₂ ^ 2) * (x - t₃ ^ 2) - 2 * α * β :=
      mul_left_cancel₀ h2 (by linear_combination hb4')
    have hyv : y = t₁ * t₂ * t₃ - α * x - β := by
      rw [hα, hβ] at hy; exact mul_left_cancel₀ h2 (by linear_combination hy)
    set xQ := x + t₁ * t₂ + t₁ * t₃ + t₂ * t₃ with hxQ
    set yQ := (t₁ + t₂) * (t₁ + t₃) * (t₂ + t₃) - (W.a₁ * xQ + W.a₃) / 2 with hyQ
    have hYQ : yQ = (t₁ + t₂) * (t₁ + t₃) * (t₂ + t₃) - α * xQ - β := by
      rw [hyQ, hα, hβ]; field_simp [h2]; ring
    have hsum : ∀ {a b : Ω}, a ^ 2 ≠ b ^ 2 → a + b ≠ 0 := fun hab h0 ↦
      hab (by rw [eq_neg_of_add_eq_zero_left h0]; ring)
    have hP : (t₁ + t₂) * (t₁ + t₃) * (t₂ + t₃) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (hsum fun hh ↦ h12 ?_) (hsum fun hh ↦ h13 ?_))
        (hsum fun hh ↦ h23 ?_)
      · linear_combination he1 - he2 - hh
      · linear_combination he1 - he3 - hh
      · linear_combination he2 - he3 - hh
    have hEqQ : W.Equation xQ yQ := by
      rw [heqiff, he1, he2, he3, hYQ, hα, hβ, hxQ]; ring
    have hQ : W.Nonsingular xQ yQ :=
      (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEqQ
    have hD : yQ - W.negY xQ yQ = 2 * ((t₁ + t₂) * (t₁ + t₃) * (t₂ + t₃)) := by
      rw [Affine.negY, hYQ, hα, hβ]; ring
    have hne : yQ ≠ W.negY xQ yQ := fun hh ↦ mul_ne_zero h2 hP (hD ▸ sub_eq_zero.mpr hh)
    have hL : W.slope xQ xQ yQ yQ = t₁ + t₂ + t₃ - α := by
      rw [Affine.slope_of_Y_ne rfl hne, div_eq_iff (sub_ne_zero.mpr hne), hD, ha2, ha4, hYQ, hα,
        hxQ]; ring
    refine ⟨.some xQ yQ hQ, ?_⟩
    rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne]
    simp only [Affine.Point.some.injEq, Affine.addX, Affine.addY, Affine.negAddY, Affine.negY, hL]
    exact ⟨by rw [ha2, hα, hxQ]; ring, by rw [ha2, hYQ, hyv, hα, hβ, hxQ]; ring⟩

lemma preimage_two_torsion_in_algClosure
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {V : Type*} [Field V] [Algebra ℚ V]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
    (T : Affine.Point (E⁄(AlgebraicClosure V))) (hT : 2 • T = 0) :
    ∃ T₀ : Affine.Point (E⁄(AlgebraicClosure ℚ)),
      Affine.Point.map (W' := E) j T₀ = T := by
  cases T with
  | zero => exact ⟨0, map_zero _⟩
  | some x y h =>
    have h2Q : (2 : AlgebraicClosure ℚ) ≠ 0 := two_ne_zero
    have h4Q : (4 : AlgebraicClosure ℚ) ≠ 0 := by
      rw [show (4 : AlgebraicClosure ℚ) = 2 * 2 by norm_num]; exact mul_ne_zero h2Q h2Q
    have h2V : (2 : AlgebraicClosure V) ≠ 0 := by
      rw [← map_ofNat j 2]; exact (map_ne_zero j).mpr h2Q
    have h4V : (4 : AlgebraicClosure V) ≠ 0 := by
      rw [show (4 : AlgebraicClosure V) = 2 * 2 by norm_num]; exact mul_ne_zero h2V h2V
    obtain ⟨e₁, e₂, e₃, h₂, h₁, h₀⟩ := cubic_vieta
      ((E⁄(AlgebraicClosure ℚ)).b₂ / 4)
      ((E⁄(AlgebraicClosure ℚ)).b₄ / 2)
      ((E⁄(AlgebraicClosure ℚ)).b₆ / 4)
    rw [div_eq_iff h4Q] at h₂ h₀
    rw [div_eq_iff h2Q] at h₁
    have hb2Q : (E⁄(AlgebraicClosure ℚ)).b₂ = -4 * (e₁ + e₂ + e₃) := by linear_combination h₂
    have hb4Q : (E⁄(AlgebraicClosure ℚ)).b₄ = 2 * (e₁ * e₂ + e₁ * e₃ + e₂ * e₃) := by
      linear_combination h₁
    have hb6Q : (E⁄(AlgebraicClosure ℚ)).b₆ = -4 * (e₁ * e₂ * e₃) := by linear_combination h₀
    have hmap_eq : (E⁄(AlgebraicClosure V)) = (E⁄(AlgebraicClosure ℚ)).map j.toRingHom := by
      ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, ← j.commutes]
    have hb2V : (E⁄(AlgebraicClosure V)).b₂ = -4 * (j e₁ + j e₂ + j e₃) := by
      rw [hmap_eq, WeierstrassCurve.map_b₂, hb2Q]
      simp only [map_mul, map_neg, map_ofNat, map_add]; rfl
    have hb4V : (E⁄(AlgebraicClosure V)).b₄ = 2 * (j e₁ * j e₂ + j e₁ * j e₃ + j e₂ * j e₃) := by
      rw [hmap_eq, WeierstrassCurve.map_b₄, hb4Q]
      simp only [map_mul, map_ofNat, map_add]; rfl
    have hb6V : (E⁄(AlgebraicClosure V)).b₆ = -4 * (j e₁ * j e₂ * j e₃) := by
      rw [hmap_eq, WeierstrassCurve.map_b₆, hb6Q]
      simp only [map_mul, map_neg, map_ofNat]; rfl
    have hy_neg : y = (E⁄(AlgebraicClosure V)).toAffine.negY x y := by
      by_contra hne
      change 2 • (Affine.Point.some x y h : (E⁄(AlgebraicClosure V)).toAffine.Point) = 0 at hT
      rw [two_nsmul, Affine.Point.add_self_of_Y_ne hne] at hT
      nomatch hT
    have hy_lin : 2 * y + (E⁄(AlgebraicClosure V)).a₁ * x + (E⁄(AlgebraicClosure V)).a₃ = 0 := by
      rw [Affine.negY] at hy_neg
      linear_combination hy_neg
    have heqV := (cubic_eq_iff hb2V hb4V hb6V h2V x y).mp ((Affine.nonsingular_iff x y).mp h).1
    rw [hy_lin, zero_pow (by omega : 2 ≠ 0)] at heqV
    have hprod : (x - j e₁) * (x - j e₂) * (x - j e₃) = 0 :=
      mul_left_cancel₀ h4V (by linear_combination -heqV)
    have hroot : x = j e₁ ∨ x = j e₂ ∨ x = j e₃ := by
      rcases mul_eq_zero.mp hprod with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    suffices hlift : ∀ e : AlgebraicClosure ℚ,
        (e - e₁) * (e - e₂) * (e - e₃) = 0 → x = j e →
        ∃ T₀ : Affine.Point (E⁄(AlgebraicClosure ℚ)), Affine.Point.map (W' := E) j T₀ = .some x y h by
      rcases hroot with hx | hx | hx
      · exact hlift e₁ (by ring) hx
      · exact hlift e₂ (by ring) hx
      · exact hlift e₃ (by ring) hx
    intro e he_root hxe
    set y₀ : AlgebraicClosure ℚ := -((E⁄(AlgebraicClosure ℚ)).a₁ * e + (E⁄(AlgebraicClosure ℚ)).a₃) / 2
    have ha1_j : (E⁄(AlgebraicClosure V)).a₁ = j (E⁄(AlgebraicClosure ℚ)).a₁ := by
      rw [hmap_eq]; rfl
    have ha3_j : (E⁄(AlgebraicClosure V)).a₃ = j (E⁄(AlgebraicClosure ℚ)).a₃ := by
      rw [hmap_eq]; rfl
    have hye : y = j y₀ := by
      dsimp [y₀]
      rw [map_div₀, map_neg, map_add, map_mul, map_ofNat, ← ha1_j, ← ha3_j, ← hxe]
      apply mul_left_cancel₀ h2V
      field_simp [h2V]
      linear_combination hy_lin
    have hEllQ : (E⁄(AlgebraicClosure ℚ)).IsElliptic :=
      inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
    have heq₀ : (E⁄(AlgebraicClosure ℚ)).toAffine.Equation e y₀ := by
      rw [cubic_eq_iff hb2Q hb4Q hb6Q h2Q, he_root, mul_zero]
      dsimp [y₀]
      field_simp [h2Q]
      ring
    have hns₀ : (E⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular e y₀ :=
      (Affine.equation_iff_nonsingular_of_Δ_ne_zero (E⁄(AlgebraicClosure ℚ)).isUnit_Δ.ne_zero).mp heq₀
    refine ⟨.some e y₀ hns₀, ?_⟩
    simp only [Affine.Point.map_some, Affine.Point.some.injEq]
    exact ⟨hxe.symm, hye.symm⟩

lemma preimage_two_pow_in_algClosure
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {V : Type*} [Field V] [Algebra ℚ V]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V) :
    ∀ (n : ℕ) (Q₀ : Affine.Point (E⁄(AlgebraicClosure ℚ)))
      (Y : Affine.Point (E⁄(AlgebraicClosure V))),
      2 ^ n • Y = Affine.Point.map (W' := E) j Q₀ →
      ∃ Q : Affine.Point (E⁄(AlgebraicClosure ℚ)), Affine.Point.map (W' := E) j Q = Y
  | 0, Q₀, Y, hY => ⟨Q₀, by simpa using hY.symm⟩
  | n + 1, Q₀, Y, hY => by
    have hY' : 2 ^ n • (2 • Y) = Affine.Point.map (W' := E) j Q₀ := by
      rw [← mul_smul, ← pow_succ]; exact hY
    obtain ⟨B₀, hB₀⟩ := preimage_two_pow_in_algClosure E j n Q₀ (2 • Y) hY'
    have hEllQ : (E⁄(AlgebraicClosure ℚ)).toAffine.IsElliptic :=
      inferInstanceAs (E.map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
    obtain ⟨Q₁, hQ₁⟩ := algClosed_exists_half (W := (E⁄(AlgebraicClosure ℚ)).toAffine) two_ne_zero B₀
    have hT : 2 • (Y - Affine.Point.map (W' := E) j Q₁) = 0 := by
      rw [nsmul_sub, ← hB₀, ← map_nsmul, hQ₁, sub_self]
    obtain ⟨T₀, hT₀⟩ := preimage_two_torsion_in_algClosure E j _ hT
    refine ⟨Q₁ + T₀, ?_⟩
    rw [map_add, hT₀, add_sub_cancel]

lemma exists_two_pow_of_coords_baseChange
    {V : Type*} [NormedField V] [CompleteSpace V] [CharZero V] [Algebra ℚ V]
    (A₀ B₀ : ℚ) [(shortCurve A₀ B₀).IsElliptic] (n : ℕ) :
    let A := algebraMap ℚ V A₀
    let B := algebraMap ℚ V B₀
    ∃ η : ℝ, 0 < η ∧ η ≤ radU A B ∧
      ∀ (x y : V) (hns : ((shortCurve A₀ B₀)⁄V).toAffine.Nonsingular x y),
        y ≠ 0 → ‖-x / y‖ ≤ η → ‖(-1 / y) / (-x / y) ^ 3 - 1‖ ≤ 1 / 2 →
        ∃ U : Affine.Point ((shortCurve A₀ B₀)⁄V), 2 ^ n • U = .some x y hns := by
  intro A B
  have hWV : ((shortCurve A₀ B₀)⁄V) = shortCurve A B := by
    change (shortCurve A₀ B₀).map (algebraMap ℚ V) = shortCurve A B
    ext <;> dsimp [shortCurve, WeierstrassCurve.map, A, B] <;> simp
  have hEll : (shortCurve A B).IsElliptic :=
    hWV ▸ inferInstanceAs ((shortCurve A₀ B₀).map (algebraMap ℚ V)).IsElliptic
  obtain ⟨η₀, hη₀_pos, hη₀⟩ := exists_two_pow_nsmul_ptOf A B n
  set η := min η₀ (radU A B)
  refine ⟨η, lt_min hη₀_pos (radU_pos A B), min_le_right _ _, fun x y hns hy hz hu ↦ ?_⟩
  let e := ptEquivOfEq hWV
  have he_some : e (.some x y hns) = .some x y (hWV ▸ hns) := ptEquivOfEq_some hWV hns
  have hpt : (.some x y (hWV ▸ hns) : (shortCurve A B).Point) = ptOf A B (-x / y) :=
    ptOf_of_coords (hWV ▸ hns) hy (hz.trans (min_le_right _ _)) hu
  obtain ⟨U₁, hU₁⟩ := hη₀ (-x / y) (hz.trans (min_le_left _ _))
  refine ⟨e.symm U₁, ?_⟩
  apply e.injective
  rw [map_nsmul, e.apply_symm_apply, he_some, hpt, hU₁]

lemma lift_rat_x_point_short
    {V : Type*} [Field V] [Algebra ℚ V]
    (A₀ B₀ q : ℚ) [(shortCurve A₀ B₀).IsElliptic]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
    (yv : V) (hyv : yv ^ 2 = (algebraMap ℚ V q) ^ 3 + algebraMap ℚ V A₀ * algebraMap ℚ V q +
      algebraMap ℚ V B₀) :
    ∃ (Q₀ : Affine.Point ((shortCurve A₀ B₀)⁄(AlgebraicClosure ℚ)))
      (Bv : Affine.Point ((shortCurve A₀ B₀)⁄V)),
      (∃ hns : ((shortCurve A₀ B₀)⁄V).toAffine.Nonsingular (algebraMap ℚ V q) yv,
        Bv = .some (algebraMap ℚ V q) yv hns) ∧
      Affine.Point.map (W' := shortCurve A₀ B₀) j Q₀ =
        Affine.Point.map (W' := shortCurve A₀ B₀) (IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)) Bv := by
  have heqV : ((shortCurve A₀ B₀)⁄V).toAffine.Equation (algebraMap ℚ V q) yv := by
    rw [Affine.equation_iff]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, shortCurve, map_zero, zero_mul,
      add_zero]
    exact hyv
  have hEllV : ((shortCurve A₀ B₀)⁄V).IsElliptic :=
    inferInstanceAs ((shortCurve A₀ B₀).map (algebraMap ℚ V)).IsElliptic
  have hnsV : ((shortCurve A₀ B₀)⁄V).toAffine.Nonsingular (algebraMap ℚ V q) yv :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero ((shortCurve A₀ B₀)⁄V).isUnit_Δ.ne_zero).mp heqV
  set rhsQ : AlgebraicClosure ℚ :=
    algebraMap ℚ (AlgebraicClosure ℚ) (q ^ 3 + A₀ * q + B₀)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq rhsQ two_pos
  have hjr_sq : (j r) ^ 2 = (algebraMap V (AlgebraicClosure V) yv) ^ 2 := by
    rw [← map_pow, hr]
    dsimp [rhsQ]
    rw [j.commutes, IsScalarTower.algebraMap_apply ℚ V (AlgebraicClosure V), ← map_pow, hyv]
    simp only [map_add, map_mul, map_pow]
  suffices hmake : ∀ r' : AlgebraicClosure ℚ, r' ^ 2 = rhsQ →
      j r' = algebraMap V (AlgebraicClosure V) yv →
      ∃ Q₀ : Affine.Point ((shortCurve A₀ B₀)⁄(AlgebraicClosure ℚ)),
        Affine.Point.map (W' := shortCurve A₀ B₀) j Q₀ =
          Affine.Point.map (W' := shortCurve A₀ B₀)
            (IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)) (.some (algebraMap ℚ V q) yv hnsV) by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hjr_sq with hj | hj
    · obtain ⟨Q₀, hQ₀⟩ := hmake r hr hj
      exact ⟨Q₀, .some _ _ hnsV, ⟨hnsV, rfl⟩, hQ₀⟩
    · obtain ⟨Q₀, hQ₀⟩ := hmake (-r) (by rw [neg_sq, hr]) (by rw [map_neg, hj, neg_neg])
      exact ⟨Q₀, .some _ _ hnsV, ⟨hnsV, rfl⟩, hQ₀⟩
  intro r' hr' hjr'
  have heqQ : ((shortCurve A₀ B₀)⁄(AlgebraicClosure ℚ)).toAffine.Equation
      (algebraMap ℚ (AlgebraicClosure ℚ) q) r' := by
    rw [Affine.equation_iff]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, shortCurve, map_zero, zero_mul,
      add_zero]
    rw [hr']
    dsimp [rhsQ]
    push_cast
    ring
  have hEllQ : ((shortCurve A₀ B₀)⁄(AlgebraicClosure ℚ)).IsElliptic :=
    inferInstanceAs ((shortCurve A₀ B₀).map (algebraMap ℚ (AlgebraicClosure ℚ))).IsElliptic
  have hnsQ : ((shortCurve A₀ B₀)⁄(AlgebraicClosure ℚ)).toAffine.Nonsingular
      (algebraMap ℚ (AlgebraicClosure ℚ) q) r' :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero
      ((shortCurve A₀ B₀)⁄(AlgebraicClosure ℚ)).isUnit_Δ.ne_zero).mp heqQ
  refine ⟨.some _ _ hnsQ, ?_⟩
  simp only [Affine.Point.map_some, Affine.Point.some.injEq]
  refine ⟨?_, hjr'⟩
  rw [j.commutes]
  exact IsScalarTower.algebraMap_apply ℚ V (AlgebraicClosure V) q

lemma approx_by_alg_point_short
    {V : Type*} [NormedField V] [CompleteSpace V] [Algebra ℚ V]
    (hdense : DenseRange (algebraMap ℚ V))
    (A₀ B₀ : ℚ) [(shortCurve A₀ B₀).IsElliptic]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
    (Rv : Affine.Point ((shortCurve A₀ B₀)⁄V)) (n : ℕ) :
    ∃ (Q₀ : Affine.Point ((shortCurve A₀ B₀)⁄(AlgebraicClosure ℚ)))
      (Bv Uv : Affine.Point ((shortCurve A₀ B₀)⁄V)),
      Affine.Point.map (W' := shortCurve A₀ B₀) j Q₀ =
        Affine.Point.map (W' := shortCurve A₀ B₀)
          (IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)) Bv ∧
      Rv - Bv = 2 ^ n • Uv := by
  let ιV := IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)
  cases Rv with
  | zero =>
    exact ⟨0, 0, 0, by
      change Affine.Point.map (W' := shortCurve A₀ B₀) j 0 =
        Affine.Point.map (W' := shortCurve A₀ B₀) ιV 0
      rw [map_zero, map_zero], by
      change (0 : Affine.Point ((shortCurve A₀ B₀)⁄V)) - 0 = 2 ^ n • 0
      simp⟩
  | some xv yv hns =>
    by_cases hyv : yv = 0
    · subst hyv
      have hneg0 : ((shortCurve A₀ B₀)⁄V).toAffine.negY xv 0 = 0 := by
        simp [Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map, shortCurve]
      have h2R : 2 • (Affine.Point.some xv 0 hns : Affine.Point ((shortCurve A₀ B₀)⁄V)) = 0 := by
        rw [two_nsmul, Affine.Point.add_of_Y_eq rfl hneg0.symm]
      have h2map : 2 • Affine.Point.map (W' := shortCurve A₀ B₀) ιV (.some xv 0 hns) = 0 := by
        rw [← map_nsmul, h2R, map_zero]
      obtain ⟨Q₀, hQ₀⟩ := preimage_two_torsion_in_algClosure (shortCurve A₀ B₀) j _ h2map
      exact ⟨Q₀, .some xv 0 hns, 0, hQ₀, by simp⟩
    · have : CharZero V := charZero_of_injective_algebraMap (algebraMap ℚ V).injective
      set A := algebraMap ℚ V A₀
      set B := algebraMap ℚ V B₀
      have hyv_pos : 0 < ‖yv‖ := norm_pos_iff.mpr hyv
      have h2ne : (2 : V) ≠ 0 := two_ne_zero
      have h2pos : 0 < ‖(2 : V)‖ := norm_pos_iff.mpr h2ne
      have hyv_sq : yv ^ 2 = xv ^ 3 + A * xv + B := by
        have heq := ((Affine.nonsingular_iff xv yv).mp hns).1
        rw [Affine.equation_iff] at heq
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map, shortCurve, map_zero,
          zero_mul, add_zero] at heq
        exact heq
      obtain ⟨η, hη_pos, _, hcoords⟩ := exists_two_pow_of_coords_baseChange (V := V) A₀ B₀ n
      set Klip : ℝ := 3 * (‖xv‖ + 1) ^ 2 + ‖A‖ + 1
      have hKlip_pos : 0 < Klip := by dsimp [Klip]; positivity
      set KR : ℝ := 3 * ‖xv‖ + ‖yv‖ + 2
      have hKR_pos : 0 < KR := by dsimp [KR]; positivity
      set tmax : ℝ := min 1 (min (1 / (30 * KR)) (η / 2))
      have htmax_pos : 0 < tmax := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
      set δ₁ : ℝ := ‖yv‖ ^ 2 * (‖(2 : V)‖ ^ 2 / 8) / Klip
      set δ₂ : ℝ := tmax * (3 / 4 * ‖(2 : V)‖ * ‖yv‖)
      set δ : ℝ := min 1 (min δ₁ δ₂)
      have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by dsimp [δ₁]; positivity)
        (by dsimp [δ₂]; positivity))
      obtain ⟨_, ⟨q, rfl⟩, hq_dist⟩ := Metric.mem_closure_iff.mp (hdense xv) δ hδ_pos
      rw [dist_eq_norm, norm_sub_rev] at hq_dist
      set qv := algebraMap ℚ V q
      by_cases hqx : qv = xv
      · obtain ⟨Q₀, Bv, ⟨hnsB, rfl⟩, hQB⟩ :=
          lift_rat_x_point_short A₀ B₀ q j yv (by dsimp [qv] at hqx; rw [hqx]; exact hyv_sq)
        have hBeq : (Affine.Point.some (algebraMap ℚ V q) yv hnsB :
            Affine.Point ((shortCurve A₀ B₀)⁄V)) = .some xv yv hns := by
          dsimp [qv] at hqx; subst hqx; rfl
        exact ⟨Q₀, .some xv yv hns, 0, hBeq ▸ hQB, by simp⟩
      · have hq_le1 : ‖qv - xv‖ ≤ 1 := hq_dist.le.trans (min_le_left _ _)
        have hq_δ1 : ‖qv - xv‖ ≤ δ₁ := hq_dist.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hq_δ2 : ‖qv - xv‖ ≤ δ₂ := hq_dist.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        have hqv_norm : ‖qv‖ ≤ ‖xv‖ + 1 := by
          have : qv = (qv - xv) + xv := by ring
          calc ‖qv‖ = ‖(qv - xv) + xv‖ := by rw [← this]
            _ ≤ ‖qv - xv‖ + ‖xv‖ := norm_add_le _ _
            _ ≤ 1 + ‖xv‖ := by linarith
            _ = ‖xv‖ + 1 := by ring
        set u : V := (qv ^ 3 + A * qv + B) / yv ^ 2
        have hu_sub : u - 1 = (qv - xv) * (qv ^ 2 + qv * xv + xv ^ 2 + A) / yv ^ 2 := by
          dsimp [u]
          have hyv2 : yv ^ 2 ≠ 0 := pow_ne_zero 2 hyv
          field_simp [hyv2]
          linear_combination -hyv_sq
        have hpoly_bound : ‖qv ^ 2 + qv * xv + xv ^ 2 + A‖ ≤ Klip := by
          have hq2 : ‖qv ^ 2‖ ≤ (‖xv‖ + 1) ^ 2 := by
            rw [norm_pow]; nlinarith [norm_nonneg qv, norm_nonneg xv]
          have hqx_m : ‖qv * xv‖ ≤ (‖xv‖ + 1) ^ 2 := by
            rw [norm_mul]; nlinarith [norm_nonneg qv, norm_nonneg xv]
          have hx2 : ‖xv ^ 2‖ ≤ (‖xv‖ + 1) ^ 2 := by
            rw [norm_pow]; nlinarith [norm_nonneg xv]
          calc ‖qv ^ 2 + qv * xv + xv ^ 2 + A‖
              ≤ ‖qv ^ 2‖ + ‖qv * xv‖ + ‖xv ^ 2‖ + ‖A‖ := by
                linarith [norm_add_le (qv ^ 2 + qv * xv + xv ^ 2) A,
                  norm_add_le (qv ^ 2 + qv * xv) (xv ^ 2), norm_add_le (qv ^ 2) (qv * xv)]
            _ ≤ Klip := by dsimp [Klip]; linarith
        have hu_bound : ‖u - 1‖ ≤ ‖(2 : V)‖ ^ 2 / 8 := by
          rw [hu_sub, norm_div, norm_mul, norm_pow, div_le_iff₀ (pow_pos hyv_pos 2)]
          have h1 : ‖qv - xv‖ * ‖qv ^ 2 + qv * xv + xv ^ 2 + A‖ ≤ δ₁ * Klip :=
            mul_le_mul hq_δ1 hpoly_bound (norm_nonneg _) (by dsimp [δ₁]; positivity)
          have h2 : δ₁ * Klip = ‖yv‖ ^ 2 * (‖(2 : V)‖ ^ 2 / 8) := by
            dsimp [δ₁]; field_simp [hKlip_pos.ne']
          linarith
        obtain ⟨w, hw_sq, hw_near⟩ := exists_sq_near_one hu_bound
        have hw_quarter : ‖w - 1‖ ≤ ‖(2 : V)‖ / 4 := by
          calc ‖w - 1‖ ≤ 2 * ‖u - 1‖ / ‖(2 : V)‖ := hw_near
            _ ≤ 2 * (‖(2 : V)‖ ^ 2 / 8) / ‖(2 : V)‖ := by gcongr
            _ = ‖(2 : V)‖ / 4 := by field_simp [h2pos.ne']; ring
        set yq : V := yv * w
        have hyq_sq : yq ^ 2 = qv ^ 3 + A * qv + B := by
          dsimp [yq]
          rw [mul_pow, hw_sq]
          dsimp [u]
          field_simp [pow_ne_zero 2 hyv]
        obtain ⟨Q₀, Bv, ⟨hnsB, rfl⟩, hQB⟩ := lift_rat_x_point_short A₀ B₀ q j yq hyq_sq
        have hsum_y_lo : 3 / 4 * ‖(2 : V)‖ * ‖yv‖ ≤ ‖yv + yq‖ := by
          have hy_eq : yv + yq = yv * (2 + (w - 1)) := by dsimp [yq]; ring
          rw [hy_eq, norm_mul]
          have h2w : 3 / 4 * ‖(2 : V)‖ ≤ ‖(2 : V) + (w - 1)‖ := by
            have heq2 : (2 : V) = ((2 : V) + (w - 1)) + (-(w - 1)) := by ring
            have : ‖(2 : V)‖ ≤ ‖(2 : V) + (w - 1)‖ + ‖-(w - 1)‖ := by
              conv_lhs => rw [heq2]
              exact norm_add_le _ _
            rw [norm_neg] at this
            linarith
          nlinarith
        have hsum_y_pos : 0 < ‖yv + yq‖ := lt_of_lt_of_le (by positivity) hsum_y_lo
        have hsum_y_ne : yv + yq ≠ 0 := norm_ne_zero_iff.mp hsum_y_pos.ne'
        have hx_ne : xv ≠ qv := fun h ↦ hqx h.symm
        have hsub_x_ne : xv - qv ≠ 0 := sub_ne_zero.mpr hx_ne
        set t : V := (xv - qv) / (yv + yq)
        have ht_ne : t ≠ 0 := div_ne_zero hsub_x_ne hsum_y_ne
        have ht_le : ‖t‖ ≤ tmax := by
          dsimp [t]
          rw [norm_div, div_le_iff₀ hsum_y_pos, norm_sub_rev]
          have h1 : tmax * (3 / 4 * ‖(2 : V)‖ * ‖yv‖) ≤ tmax * ‖yv + yq‖ :=
            mul_le_mul_of_nonneg_left hsum_y_lo htmax_pos.le
          dsimp [δ₂] at hq_δ2
          linarith
        have ht_le1 : ‖t‖ ≤ 1 := ht_le.trans (min_le_left _ _)
        have ht_KR : ‖t‖ ≤ 1 / (30 * KR) :=
          ht_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have ht_η : ‖t‖ ≤ η / 2 :=
          ht_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        set α : V := 1 - (xv + qv) * t ^ 2
        set β : V := 1 - (2 * xv + qv) * t ^ 2 + yv * t ^ 3
        have ht2_le : ‖t ^ 2‖ ≤ ‖t‖ := pow_norm_le_of_le_one ht_le1 (by omega)
        have ht3_le : ‖t ^ 3‖ ≤ ‖t‖ := pow_norm_le_of_le_one ht_le1 (by omega)
        have hα_30 : ‖α - 1‖ ≤ 1 / 30 := by
          have heq : α - 1 = -((xv + qv) * t ^ 2) := by dsimp [α]; ring
          rw [heq, norm_neg, norm_mul]
          have hxq : ‖xv + qv‖ ≤ KR := by
            dsimp [KR]; linarith [norm_add_le xv qv, norm_nonneg yv, norm_nonneg xv]
          have h1 : ‖xv + qv‖ * ‖t ^ 2‖ ≤ KR * (1 / (30 * KR)) :=
            mul_le_mul hxq (ht2_le.trans ht_KR) (norm_nonneg _) hKR_pos.le
          have h2 : KR * (1 / (30 * KR)) = 1 / 30 := by field_simp [hKR_pos.ne']
          linarith
        have hβ_30 : ‖β - 1‖ ≤ 1 / 30 := by
          have heq : β - 1 = -(2 * xv + qv) * t ^ 2 + yv * t ^ 3 := by dsimp [β]; ring
          rw [heq]
          have h2le : ‖(2 : V)‖ ≤ 2 := by simpa using norm_natCast_le_self (V := V) 2
          have h2xq : ‖-(2 * xv + qv)‖ ≤ 2 * ‖xv‖ + ‖qv‖ := by
            rw [norm_neg]
            calc ‖2 * xv + qv‖ ≤ ‖2 * xv‖ + ‖qv‖ := norm_add_le _ _
              _ = ‖(2 : V)‖ * ‖xv‖ + ‖qv‖ := by rw [norm_mul]
              _ ≤ 2 * ‖xv‖ + ‖qv‖ := by nlinarith [norm_nonneg xv]
          have hp1 : ‖-(2 * xv + qv) * t ^ 2‖ ≤ (3 * ‖xv‖ + 1) * ‖t‖ := by
            rw [norm_mul]
            exact mul_le_mul (by linarith) ht2_le (norm_nonneg _) (by positivity)
          have hp2 : ‖yv * t ^ 3‖ ≤ ‖yv‖ * ‖t‖ := by
            rw [norm_mul]; gcongr
          calc ‖-(2 * xv + qv) * t ^ 2 + yv * t ^ 3‖
              ≤ ‖-(2 * xv + qv) * t ^ 2‖ + ‖yv * t ^ 3‖ := norm_add_le _ _
            _ ≤ KR * ‖t‖ := by dsimp [KR]; nlinarith [norm_nonneg t]
            _ ≤ KR * (1 / (30 * KR)) := by gcongr
            _ = 1 / 30 := by field_simp [hKR_pos.ne']
        have hβ_pos : 0 < ‖β‖ := by linarith [(norm_sub_one_bounds hβ_30).1]
        have hβ_ne : β ≠ 0 := norm_ne_zero_iff.mp hβ_pos.ne'
        let W_V := (shortCurve A₀ B₀)⁄V
        have hsub_pt : ∃ hnsD : W_V.toAffine.Nonsingular
            (W_V.toAffine.addX xv qv (W_V.toAffine.slope xv qv yv (W_V.toAffine.negY qv yq)))
            (W_V.toAffine.addY xv qv yv (W_V.toAffine.slope xv qv yv (W_V.toAffine.negY qv yq))),
            (Affine.Point.some xv yv hns : Affine.Point W_V) - .some qv yq hnsB =
              .some _ _ hnsD := by
          rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx_ne]
          exact ⟨_, rfl⟩
        obtain ⟨hnsD, hsub_pt_eq⟩ := hsub_pt
        set ℓ := W_V.toAffine.slope xv qv yv (W_V.toAffine.negY qv yq)
        have hℓ_eq : ℓ = 1 / t := by
          dsimp [ℓ, t]
          rw [W_V.toAffine.slope_of_X_ne hx_ne]
          simp only [W_V, WeierstrassCurve.baseChange, WeierstrassCurve.map,
            shortCurve, map_zero, zero_mul, sub_zero]
          field_simp [hsub_x_ne, hsum_y_ne]
          ring
        set xD := W_V.toAffine.addX xv qv ℓ
        set yD := W_V.toAffine.addY xv qv yv ℓ
        have hxD_eq : xD = α / t ^ 2 := by
          dsimp [xD, Affine.addX]
          simp only [W_V, WeierstrassCurve.baseChange, WeierstrassCurve.map,
            shortCurve, map_zero, zero_mul, sub_zero]
          rw [hℓ_eq]
          dsimp [α]
          field_simp [ht_ne]
          ring
        have hyD_eq : yD = -β / t ^ 3 := by
          have hxD_def : W_V.toAffine.addX xv qv ℓ = xD := rfl
          dsimp [yD]
          simp only [Affine.addY, Affine.negAddY, Affine.negY, hxD_def]
          simp only [W_V, WeierstrassCurve.baseChange, WeierstrassCurve.map, shortCurve,
            map_zero, zero_mul, sub_zero]
          rw [hℓ_eq, hxD_eq]
          dsimp [α, β]
          field_simp [ht_ne]
          ring
        have hyD_ne : yD ≠ 0 := by
          rw [hyD_eq]
          exact div_ne_zero (neg_ne_zero.mpr hβ_ne) (pow_ne_zero 3 ht_ne)
        have hzD_eq : -xD / yD = t * α / β := by
          rw [hxD_eq, hyD_eq]; field_simp [ht_ne, hβ_ne]
        have huD_eq : (-1 / yD) / (-xD / yD) ^ 3 = β ^ 2 / α ^ 3 := by
          have hα_pos : 0 < ‖α‖ := by linarith [(norm_sub_one_bounds hα_30).1]
          have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp hα_pos.ne'
          rw [hzD_eq, hyD_eq]
          field_simp [ht_ne, hα_ne, hβ_ne]
        have hzD_le : ‖-xD / yD‖ ≤ η := by
          rw [hzD_eq, norm_div, norm_mul, div_le_iff₀ hβ_pos]
          have hα_hi : ‖α‖ ≤ 31 / 30 := by linarith [(norm_sub_one_bounds hα_30).2]
          have hβ_lo : 29 / 30 ≤ ‖β‖ := by linarith [(norm_sub_one_bounds hβ_30).1]
          have h1 : ‖t‖ * ‖α‖ ≤ (η / 2) * (31 / 30) :=
            mul_le_mul ht_η hα_hi (norm_nonneg _) (by positivity)
          have h2 : η * (29 / 30) ≤ η * ‖β‖ :=
            mul_le_mul_of_nonneg_left hβ_lo hη_pos.le
          linarith
        have huD_le : ‖(-1 / yD) / (-xD / yD) ^ 3 - 1‖ ≤ 1 / 2 := by
          rw [huD_eq]; exact sq_div_cube_near_one hα_30 hβ_30
        obtain ⟨Uv, hUv⟩ := hcoords xD yD hnsD hyD_ne hzD_le huD_le
        exact ⟨Q₀, .some qv yq hnsB, Uv, hQB, hsub_pt_eq.trans hUv.symm⟩

def toShortChange (E : WeierstrassCurve ℚ) : VariableChange ℚ :=
  ⟨1, -E.b₂ / 12, -E.a₁ / 2, -(E.a₃ + (-E.b₂ / 12) * E.a₁) / 2⟩

lemma toShortChange_eq_short (E : WeierstrassCurve ℚ) :
    toShortChange E • E = shortCurve (toShortChange E • E).a₄ (toShortChange E • E).a₆ := by
  ext
  · simp [toShortChange, shortCurve, variableChange_a₁]; ring
  · simp [toShortChange, shortCurve, variableChange_a₂, WeierstrassCurve.b₂]; ring
  · simp [toShortChange, shortCurve, variableChange_a₃]; ring
  · rfl
  · rfl

def shortEquivBaseChange (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (F : Type*) [Field F] [Algebra ℚ F] :
    let W₀ := shortCurve (toShortChange E • E).a₄ (toShortChange E • E).a₆
    Affine.Point (W₀⁄F) ≃+ Affine.Point (E⁄F) := by
  intro W₀
  let CF : VariableChange F := (toShortChange E).map (algebraMap ℚ F)
  have hEllEF : (E⁄F).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ F)).IsElliptic
  have hcurve : (W₀⁄F) = CF • (E⁄F) := by
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ F).injective
    have h1 : W₀ = toShortChange E • E := (toShortChange_eq_short E).symm
    rw [h1]
    change (toShortChange E • E).map (algebraMap ℚ F) =
      (toShortChange E).map (algebraMap ℚ F) • E.map (algebraMap ℚ F)
    ext <;> simp [toShortChange, variableChange_def, WeierstrassCurve.map, VariableChange.map] <;>
      push_cast <;> ring
  exact (ptEquivOfEq hcurve).trans (equivVariableChange' (E⁄F) CF)

lemma shortEquivBaseChange_commutes (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    {F₁ F₂ : Type*} [Field F₁] [Field F₂] [Algebra ℚ F₁] [Algebra ℚ F₂]
    (f : F₁ →ₐ[ℚ] F₂)
    (P : Affine.Point ((shortCurve (toShortChange E • E).a₄ (toShortChange E • E).a₆)⁄F₁)) :
    Affine.Point.map (W' := E) f (shortEquivBaseChange E F₁ P) =
      shortEquivBaseChange E F₂
        (Affine.Point.map (W' := shortCurve (toShortChange E • E).a₄ (toShortChange E • E).a₆) f P) := by
  have : (E⁄F₁).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ F₁)).IsElliptic
  have : (E⁄F₂).IsElliptic := inferInstanceAs (E.map (algebraMap ℚ F₂)).IsElliptic
  cases P with
  | zero =>
    change Affine.Point.map (W' := E) f ((shortEquivBaseChange E F₁) 0) =
      (shortEquivBaseChange E F₂) (Affine.Point.map (W' := _) f 0)
    rw [map_zero, map_zero, map_zero, map_zero]
  | some x y h =>
    have happ₁ (C : VariableChange F₁) (Q) : equivVariableChange' (E⁄F₁) C Q =
        mapVariableChangeFun' (E⁄F₁) C Q := rfl
    have happ₂ (C : VariableChange F₂) (Q) : equivVariableChange' (E⁄F₂) C Q =
        mapVariableChangeFun' (E⁄F₂) C Q := rfl
    unfold shortEquivBaseChange
    simp only [AddEquiv.trans_apply, ptEquivOfEq_some, happ₁, happ₂, Affine.Point.map_some]
    simp [mapVariableChangeFun', VariableChange.map, Affine.Point.map_some]

lemma local_fixed_descends_gen {K V : Type*} [Field K] [CharZero K] [Field V] [Algebra K V]
    (E : WeierstrassCurve.Affine K)
    (P : Affine.Point (E⁄(AlgebraicClosure V)))
    (hf : ∀ τ : Field.absoluteGaloisGroup V,
      Affine.Point.map (W' := E) (τ.restrictScalars K).toAlgHom P = P) :
    ∃ Rv : Affine.Point (E⁄V),
      Affine.Point.map (W' := E) (IsScalarTower.toAlgHom K V (AlgebraicClosure V)) Rv = P := by
  have : CharZero V := charZero_of_injective_algebraMap (algebraMap K V).injective
  have : IsGalois V (AlgebraicClosure V) := IsGalois.mk
  cases P with
  | zero => exact ⟨0, map_zero _⟩
  | some x y H =>
    have hxy (τ : Gal(AlgebraicClosure V/V)) : τ x = x ∧ τ y = y :=
      Affine.Point.some.inj (hf τ)
    obtain ⟨u, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun τ ↦ (hxy τ).1
    obtain ⟨v, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun τ ↦ (hxy τ).2
    let ιV := IsScalarTower.toAlgHom K V (AlgebraicClosure V)
    exact ⟨.some u v ((E.baseChange_nonsingular ιV.injective u v).mp H), rfl⟩

theorem local_alg_coboundary_of_torsion
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (V : Type*) [NormedField V] [CompleteSpace V] [Algebra ℚ V]
    (hdense : DenseRange (algebraMap ℚ V))
    (n : ℕ)
    (c : Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ)))
    (hc_tor : ∀ σ, 2 ^ n • c σ = 0)
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V)
    (hcomm : ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure ℚ),
      τ.toAlgHom (j x) = j ((Field.absoluteGaloisGroup.map (algebraMap ℚ V) τ).toAlgHom x))
    (P : Affine.Point (E⁄(AlgebraicClosure V)))
    (hP : ∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup ℚ),
      (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
        Affine.Point.map (W' := E) j (c σ) =
          Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) :
    ∃ Q : Affine.Point (E⁄(AlgebraicClosure ℚ)),
      ∀ τ : Field.absoluteGaloisGroup V,
        c (Field.absoluteGaloisGroup.map (algebraMap ℚ V) τ) =
          Affine.Point.map (W' := E)
            (Field.absoluteGaloisGroup.map (algebraMap ℚ V) τ).toAlgHom Q - Q := by
  let ιV := IsScalarTower.toAlgHom ℚ V (AlgebraicClosure V)
  have hf (τ : Field.absoluteGaloisGroup V) :
      Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom (2 ^ n • P) = 2 ^ n • P := by
    let σ := Field.absoluteGaloisGroup.map (algebraMap ℚ V) τ
    have h1 := congrArg (2 ^ n • ·) (hP τ σ (hcomm τ))
    rw [← map_nsmul, hc_tor σ, map_zero, nsmul_sub, ← map_nsmul] at h1
    exact sub_eq_zero.mp h1.symm
  obtain ⟨Rv, hRv⟩ := local_fixed_descends_gen (K := ℚ) (V := V) E (2 ^ n • P) hf
  set A₀ := (toShortChange E • E).a₄
  set B₀ := (toShortChange E • E).a₆
  have hEllW : (shortCurve A₀ B₀).IsElliptic :=
    toShortChange_eq_short E ▸ inferInstanceAs (toShortChange E • E).IsElliptic
  let φQ := shortEquivBaseChange E (AlgebraicClosure ℚ)
  let φV := shortEquivBaseChange E V
  obtain ⟨Q₀_W, Bv_W, Uv_W, hQB_W, hsub_W⟩ :=
    approx_by_alg_point_short hdense A₀ B₀ j (φV.symm Rv) n
  set Q₀ := φQ Q₀_W
  set Bv := φV Bv_W
  set Uv := φV Uv_W
  have hQB : Affine.Point.map (W' := E) j Q₀ = Affine.Point.map (W' := E) ιV Bv := by
    dsimp [Q₀, Bv]
    rw [shortEquivBaseChange_commutes E j Q₀_W, shortEquivBaseChange_commutes E ιV Bv_W, hQB_W]
  have hsub : Rv - Bv = 2 ^ n • Uv := by
    dsimp [Bv, Uv]
    calc Rv - φV Bv_W = φV (φV.symm Rv) - φV Bv_W := by rw [φV.apply_symm_apply]
      _ = φV (φV.symm Rv - Bv_W) := (map_sub φV _ _).symm
      _ = φV (2 ^ n • Uv_W) := by rw [hsub_W]
      _ = 2 ^ n • φV Uv_W := map_nsmul φV _ _
  set P' : Affine.Point (E⁄(AlgebraicClosure V)) := P - Affine.Point.map (W' := E) ιV Uv
  have h2P' : 2 ^ n • P' = Affine.Point.map (W' := E) j Q₀ := by
    dsimp [P']
    rw [nsmul_sub, ← hRv, ← map_nsmul, ← hsub, ← map_sub, sub_sub_cancel, hQB]
  obtain ⟨Q, hQ⟩ := preimage_two_pow_in_algClosure E j n Q₀ P' h2P'
  refine ⟨Q, fun τ ↦ ?_⟩
  let σ := Field.absoluteGaloisGroup.map (algebraMap ℚ V) τ
  apply Affine.Point.map_injective (W' := E) j
  rw [hP τ σ (hcomm τ), map_sub]
  have hU_fix : Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom
      (Affine.Point.map (W' := E) ιV Uv) = Affine.Point.map (W' := E) ιV Uv := by
    rw [Affine.Point.map_map]
    have hcomp : (τ.restrictScalars ℚ).toAlgHom.comp ιV = ιV := by
      ext v
      exact τ.commutes v
    rw [hcomp]
  have hjσ : Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) σ.toAlgHom Q) =
      Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P' := by
    rw [← hQ]
    cases Q with
    | zero =>
      change Affine.Point.map (W' := E) j (Affine.Point.map (W' := E) σ.toAlgHom 0) =
        Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom (Affine.Point.map (W' := E) j 0)
      simp only [map_zero]
    | some x y _ =>
      simp only [Affine.Point.map_some, Affine.Point.some.injEq]
      exact ⟨(hcomm τ x).symm, (hcomm τ y).symm⟩
  rw [hjσ, hQ]
  dsimp [P']
  rw [map_sub, hU_fix]
  abel

lemma denseRange_inf (v : NumberField.InfinitePlace ℚ) :
    DenseRange (algebraMap ℚ v.Completion) := by
  have hd : DenseRange ((↑) : WithAbs v.1 → v.Completion) :=
    NumberField.InfinitePlace.Completion.denseRange_coe (v := v)
  have heq : (algebraMap ℚ v.Completion : ℚ → v.Completion) =
      ((↑) : WithAbs v.1 → v.Completion) ∘ (WithAbs.equiv v.1).symm := by
    funext q
    let f₁ : ℚ →+* v.Completion := algebraMap ℚ v.Completion
    let f₂ : ℚ →+* v.Completion :=
      (algebraMap (WithAbs v.1) v.Completion).comp (WithAbs.equiv v.1).symm.toRingHom
    exact RingHom.congr_fun (Subsingleton.elim f₁ f₂) q
  rw [heq]
  exact hd.comp (WithAbs.equiv v.1).symm.surjective.denseRange
    (NumberField.InfinitePlace.Completion.continuous_coe (v := v))

end LocalApproximationAndLift

end

end KummerLocalDiv

namespace KummerSelmerMain

open CategoryTheory Limits TopRep ContRepresentation ContinuousCohomology
open WeierstrassCurve WeierstrassCurve.Affine NumberField IsDedekindDomain
open scoped Classical BigOperators

noncomputable section

section DegreeOneHelper

universe u v w

section Complex

variable {k : Type u} [Ring k] [TopologicalSpace k]
  (K : CochainComplex (TopModuleCat.{w} k) ℕ) (i : ℕ)

theorem iCycles_injective : Function.Injective (K.iCycles i) := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.hom (TopModuleCat.kerι (K.d i (i + 1))) = K.iCycles i :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  intro a b h
  have key (a) : (e.hom a).1 = K.iCycles i a :=
    (TopModuleCat.kerι_apply _ _).symm.trans
      ((ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom he a))
  have h1 : e.hom a = e.hom b := Subtype.ext ((key a).trans (h.trans (key b).symm))
  calc a = e.inv (e.hom a) := by
        rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]
    _ = e.inv (e.hom b) := by rw [h1]
    _ = b := by rw [← ConcreteCategory.comp_apply, e.hom_inv_id, ConcreteCategory.id_apply]

theorem exists_cycles_of_d_eq_zero (s : K.X i) (hs : K.d i (i + 1) s = 0) :
    ∃ z : K.cycles i, K.iCycles i z = s := by
  let e := IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel i (i + 1) (by simp))
    (TopModuleCat.isLimitKer (K.d i (i + 1)))
  have he : CategoryStruct.comp e.inv (K.iCycles i) = TopModuleCat.kerι (K.d i (i + 1)) :=
    IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero
  let k₀ : TopModuleCat.ker (K.d i (i + 1)) := ⟨s, hs⟩
  refine ⟨e.inv k₀, ?_⟩
  have h1 := ConcreteCategory.congr_hom he k₀
  exact h1.trans (TopModuleCat.kerι_apply _ k₀)

theorem d_iCycles (z : K.cycles i) : K.d i (i + 1) (K.iCycles i z) = 0 :=
  ConcreteCategory.congr_hom (K.iCycles_d i (i + 1)) z

theorem iCycles_toCycles (b : K.X i) :
    K.iCycles (i + 1) (K.toCycles i (i + 1) b) = K.d i (i + 1) b :=
  ConcreteCategory.congr_hom (K.toCycles_i i (i + 1)) b

theorem homologyπ_toCycles (b : K.X i) : K.homologyπ (i + 1) (K.toCycles i (i + 1) b) = 0 :=
  ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ i (i + 1)) b

private def cokerIso :
    K.homology (i + 1) ≅ TopModuleCat.coker (K.toCycles i (i + 1)) :=
  IsColimit.coconePointUniqueUpToIso (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1)))

private theorem cokerIso_spec :
    CategoryStruct.comp (K.homologyπ (i + 1)) (cokerIso K i).hom =
      TopModuleCat.cokerπ (K.toCycles i (i + 1)) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (K.homologyIsCokernel i (i + 1) (by simp))
    (TopModuleCat.isColimitCoker (K.toCycles i (i + 1))) WalkingParallelPair.one

theorem exists_toCycles_of_homologyπ_eq_zero (z : K.cycles (i + 1))
    (h : K.homologyπ (i + 1) z = 0) : ∃ b : K.X i, K.toCycles i (i + 1) b = z := by
  have h1 : (K.toCycles i (i + 1)).hom.range.mkQ z = (cokerIso K i).hom (K.homologyπ (i + 1) z) :=
    (ConcreteCategory.congr_hom (cokerIso_spec K i) z).symm
  rw [h, map_zero] at h1
  exact (Submodule.Quotient.mk_eq_zero _).mp h1

end Complex

section Rep

variable {k : Type u} {G H : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

variable (X : TopRep k G)

theorem inv₀ (b : (homogeneousCochains X).X 0) (g x : G) :
    X.ρ g (b.1 (g⁻¹ * x)) = b.1 x :=
  DFunLike.congr_fun (b.2 g) x

theorem inv₁ (s : (homogeneousCochains X).X 1) (g x y : G) :
    X.ρ g (s.1 (g⁻¹ * x) (g⁻¹ * y)) = s.1 x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (s.2 g) x) y

theorem d₀_apply (b : (homogeneousCochains X).X 0) (x y : G) :
    (((homogeneousCochains X).d 0 1).hom b).1 x y = b.1 y - b.1 x := by
  rw [homogeneousCochains.d_apply]; rfl

theorem d₁_apply (s : (homogeneousCochains X).X 1) (x y z : G) :
    (((homogeneousCochains X).d 1 2).hom s).1 x y z = s.1 y z - (s.1 x z - s.1 x y) := by
  rw [homogeneousCochains.d_apply]; rfl

def inhom (z : cocycles X 1) : G → X :=
  fun σ ↦ ((homogeneousCochains X).iCycles 1 z).1 1 σ

variable {X}

theorem cochain_eq (z : cocycles X 1) (x y : G) :
    ((homogeneousCochains X).iCycles 1 z).1 x y = inhom X z y - inhom X z x := by
  have h := d_iCycles (homogeneousCochains X) 1 z
  have h2 := d₁_apply X ((homogeneousCochains X).iCycles 1 z) 1 x y
  have h3 : (((homogeneousCochains X).d 1 2).hom ((homogeneousCochains X).iCycles 1 z)).1 1 x y
      = 0 := congrArg (fun t ↦ t.1 1 x y) h
  rw [h3] at h2
  show _ = ((homogeneousCochains X).iCycles 1 z).1 1 y - ((homogeneousCochains X).iCycles 1 z).1 1 x
  exact sub_eq_zero.mp h2.symm

theorem inhom_sub (z z' : cocycles X 1) (σ : G) :
    inhom X (z - z') σ = inhom X z σ - inhom X z' σ := by
  show ((homogeneousCochains X).iCycles 1 (z - z')).1 1 σ = _
  rw [map_sub]; rfl

theorem inhom_of_π_eq_zero (z : cocycles X 1) (h : π X 1 z = 0) :
    ∃ a : X, ∀ σ, inhom X z σ = X.ρ σ a - a := by
  obtain ⟨b, hb⟩ := exists_toCycles_of_homologyπ_eq_zero (homogeneousCochains X) 0 z h
  refine ⟨b.1 1, fun σ ↦ ?_⟩
  have h1 : (homogeneousCochains X).iCycles 1 z = (homogeneousCochains X).d 0 1 b := by
    rw [← hb]; exact iCycles_toCycles _ 0 b
  have h2 := inv₀ X b σ σ
  rw [inv_mul_cancel] at h2
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = _
  rw [h1, h2]
  exact d₀_apply X b 1 σ

theorem π_eq_zero_of_inhom (z : cocycles X 1) (a : X) (h : ∀ σ, inhom X z σ = X.ρ σ a - a) :
    π X 1 z = 0 := by
  let f : C(G, X) := ((homogeneousCochains X).iCycles 1 z).1 1 + ContinuousMap.const G a
  have hf (σ : G) : f σ = X.ρ σ a := by
    show inhom X z σ + a = _; rw [h σ]; abel
  have hmem : f ∈ ((resolution' X).X 0).ρ.invariants := by
    intro g; ext x; show X.ρ g (f (g⁻¹ * x)) = f x
    have hm : X.ρ g (X.ρ (g⁻¹ * x) a) = X.ρ (g * (g⁻¹ * x)) a := by
      rw [map_mul X.ρ g (g⁻¹ * x)]; rfl
    rw [hf, hf, hm, mul_inv_cancel_left]
  let b : (homogeneousCochains X).X 0 := ⟨f, hmem⟩
  have hb : (homogeneousCochains X).toCycles 0 1 b = z := by
    apply iCycles_injective
    rw [iCycles_toCycles (homogeneousCochains X) 0 b]
    apply Subtype.ext; ext x y
    rw [cochain_eq z x y, h, h]
    refine (d₀_apply X b x y).trans ?_
    show f y - f x = _; rw [hf, hf]; abel
  rw [← hb]
  exact homologyπ_toCycles _ 0 b

theorem exists_cocycles_of_crossed (X : TopRep k G) (c : G → X) (hc_cont : Continuous c)
    (hc_mul : ∀ σ τ : G, c (σ * τ) = c σ + X.ρ σ (c τ)) :
    ∃ z : cocycles X 1, inhom X z = c := by
  have hc1 : c 1 = 0 := by
    have h := hc_mul 1 1
    rw [mul_one, map_one] at h
    change c 1 = c 1 + c 1 at h
    exact left_eq_add.mp h
  let fc : C(G, X) := ⟨c, hc_cont⟩
  let s₀ : ((resolution' X).X 1) := (TopRep.d X 1).hom fc
  have hs₀_apply (x y : G) : s₀ x y = c y - c x := rfl
  have hinv : s₀ ∈ ((resolution' X).X 1).ρ.invariants := by
    intro g; ext x y
    show X.ρ g (s₀ (g⁻¹ * x) (g⁻¹ * y)) = s₀ x y
    rw [hs₀_apply, hs₀_apply, map_sub, hc_mul, hc_mul, map_add, map_add]
    have h1 (u : G) : X.ρ g (X.ρ g⁻¹ (c u)) = c u := by
      have hm := LinearMap.congr_fun (ContinuousLinearMap.coe_inj.mpr (map_mul X.ρ g g⁻¹)) (c u)
      simp only [mul_inv_cancel, map_one] at hm
      exact hm.symm
    rw [h1 x, h1 y]
    abel
  let s : (homogeneousCochains X).X 1 := ⟨s₀, hinv⟩
  have hds : ((homogeneousCochains X).d 1 2).hom s = 0 := by
    apply Subtype.ext; ext x y w
    rw [d₁_apply]
    change s₀ y w - (s₀ x w - s₀ x y) = 0
    rw [hs₀_apply, hs₀_apply, hs₀_apply]
    abel
  obtain ⟨z, hz⟩ := exists_cycles_of_d_eq_zero (homogeneousCochains X) 1 s hds
  refine ⟨z, funext fun σ ↦ ?_⟩
  show ((homogeneousCochains X).iCycles 1 z).1 1 σ = c σ
  rw [hz]
  change s₀ 1 σ = c σ
  rw [hs₀_apply, hc1, sub_zero]

variable (φ : H →ₜ* G)

theorem map_π (z : cocycles X 1) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) =
      π (res (φ : H →* G) X) 1 (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) :=
  ConcreteCategory.congr_hom (π_map φ (𝟙 (res (φ : H →* G) X)) 1) z

theorem inhom_cocyclesMap (z : cocycles X 1) (τ : H) :
    inhom (res (φ : H →* G) X) (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z) τ =
      inhom X z (φ τ) := by
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cochainsMap φ (𝟙 (res (φ : H →* G) X))) 1) z
  show ((homogeneousCochains (res (φ : H →* G) X)).iCycles 1
    (cocyclesMap φ (𝟙 (res (φ : H →* G) X)) 1 z)).1 1 τ = _
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [h]
  show ((homogeneousCochains X).iCycles 1 z).1 (φ 1) (φ τ) = _
  rw [map_one]; rfl

theorem map_π_eq_zero_of_inhom (z : cocycles X 1) (a : X)
    (ha : ∀ τ : H, inhom X z (φ τ) = X.ρ (φ τ) a - a) :
    ContinuousCohomology.map φ (𝟙 (res (φ : H →* G) X)) 1 (π X 1 z) = 0 := by
  rw [map_π]
  exact π_eq_zero_of_inhom _ a fun τ ↦ (inhom_cocyclesMap φ z τ).trans (ha τ)

end Rep

end DegreeOneHelper

section KummerFiberBound

lemma lift_algClosure_commutes_gen {K V : Type*} [Field K] [Field V] [Algebra K V] :
    ∃ j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V,
      ∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure K),
        τ.toAlgHom (j x) = j ((Field.absoluteGaloisGroup.map (algebraMap K V) τ).toAlgHom x) := by
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure V := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure K) (AlgebraicClosure V) := j.toAlgebra
  refine ⟨j, fun τ x ↦ ?_⟩
  exact (AlgEquiv.restrictNormal_commutes (τ.restrictScalars K) (AlgebraicClosure K) x).symm

lemma rat_point_descent_gen {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) :
    ∃ ι : Affine.Point (E⁄K) →+ Affine.Point (E⁄(AlgebraicClosure K)),
      Function.Injective ι ∧
      (∀ X : Affine.Point (E⁄(AlgebraicClosure K)),
        (∀ σ : Field.absoluteGaloisGroup K, Affine.Point.map (W' := E) σ.toAlgHom X = X) →
          ∃ R : Affine.Point (E⁄K), ι R = X) := by
  have : IsGalois K (AlgebraicClosure K) := IsGalois.mk
  refine ⟨Affine.Point.baseChange (W' := E) K (AlgebraicClosure K),
    Affine.Point.map_injective (Algebra.ofId K (AlgebraicClosure K)), fun X hX ↦ ?_⟩
  rcases X with _ | ⟨x, y, h⟩
  · exact ⟨0, rfl⟩
  · have hxy (σ : Gal(AlgebraicClosure K/K)) : σ x = x ∧ σ y = y :=
      Affine.Point.some.inj (hX σ)
    obtain ⟨a, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ ↦ (hxy σ).1
    obtain ⟨b, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ ↦ (hxy σ).2
    have h' : (E⁄K).Nonsingular a b :=
      (E.baseChange_nonsingular (Algebra.ofId K (AlgebraicClosure K)).injective a b).mp h
    exact ⟨Affine.Point.some a b h', rfl⟩

lemma rat_point_descent (E : WeierstrassCurve.Affine ℚ) :
    ∃ ι : E.Point →+ Affine.Point (E⁄(AlgebraicClosure ℚ)),
      Function.Injective ι ∧
      (∀ X : Affine.Point (E⁄(AlgebraicClosure ℚ)),
        (∀ σ : Field.absoluteGaloisGroup ℚ, Affine.Point.map (W' := E) σ.toAlgHom X = X) →
          ∃ R : E.Point, ι R = X) := by
  obtain ⟨ι₀, hι₀_inj, hι₀_desc⟩ := rat_point_descent_gen E
  have heq : (E⁄ℚ) = E := E.map_id
  let e : E.Point ≃+ Affine.Point (E⁄ℚ) := heq ▸ AddEquiv.refl E.Point
  refine ⟨ι₀.comp e.toAddMonoidHom, hι₀_inj.comp e.injective, fun X hX ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hι₀_desc X hX
  exact ⟨e.symm R₀, by change ι₀ (e (e.symm R₀)) = X; rw [e.apply_symm_apply, hR₀]⟩

theorem selmer_card_le_mul
    (local_lift : ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (V : Type) [NormedField V] [CompleteSpace V] [Algebra ℚ V],
      DenseRange (algebraMap ℚ V) →
      ∀ (n : ℕ) (c : Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))),
        (∀ σ, 2 ^ n • c σ = 0) →
        ∀ (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure V),
          (∀ (τ : Field.absoluteGaloisGroup V) (x : AlgebraicClosure ℚ),
            τ.toAlgHom (j x) = j ((Field.absoluteGaloisGroup.map (algebraMap ℚ V) τ).toAlgHom x)) →
          ∀ P : Affine.Point (E⁄(AlgebraicClosure V)),
            (∀ (τ : Field.absoluteGaloisGroup V) (σ : Field.absoluteGaloisGroup ℚ),
              (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
                Affine.Point.map (W' := E) j (c σ) =
                  Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) →
            ∃ Q : Affine.Point (E⁄(AlgebraicClosure ℚ)),
              ∀ τ : Field.absoluteGaloisGroup V,
                c (Field.absoluteGaloisGroup.map (algebraMap ℚ V) τ) =
                  Affine.Point.map (W' := E)
                    (Field.absoluteGaloisGroup.map (algebraMap ℚ V) τ).toAlgHom Q - Q)
    (hdense_inf : ∀ v : InfinitePlace ℚ, DenseRange (algebraMap ℚ v.Completion))
    (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
    (hfinP : Finite E.Point) (hfinSha : Finite E.tateShafarevich)
    (n : ℕ)
    (S : Finset (Field.absoluteGaloisGroup ℚ → Affine.Point (E⁄(AlgebraicClosure ℚ))))
    (hS : ∀ c ∈ S, (∀ P, IsOpen {σ | c σ = P}) ∧
      (∀ σ τ, c (σ * τ) = c σ + Affine.Point.map (W' := E) σ.toAlgHom (c τ)) ∧
      (∀ σ, 2 ^ n • c σ = 0) ∧
      (∀ (v : InfinitePlace ℚ) (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure v.Completion),
        ∃ P : Affine.Point (E⁄(AlgebraicClosure v.Completion)),
          ∀ (τ : Field.absoluteGaloisGroup v.Completion) (σ : Field.absoluteGaloisGroup ℚ),
            (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
              Affine.Point.map (W' := E) j (c σ) =
                Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P) ∧
      (∀ (v : HeightOneSpectrum (𝓞 ℚ))
          (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure (v.adicCompletion ℚ)),
        ∃ P : Affine.Point (E⁄(AlgebraicClosure (v.adicCompletion ℚ))),
          ∀ (τ : Field.absoluteGaloisGroup (v.adicCompletion ℚ))
            (σ : Field.absoluteGaloisGroup ℚ),
            (∀ x, τ.toAlgHom (j x) = j (σ.toAlgHom x)) →
              Affine.Point.map (W' := E) j (c σ) =
                Affine.Point.map (W' := E) (τ.restrictScalars ℚ).toAlgHom P - P))
    (hsep : ∀ c ∈ S, ∀ d ∈ S,
      (∃ T : Affine.Point (E⁄(AlgebraicClosure ℚ)), 2 ^ n • T = 0 ∧
        ∀ σ, c σ - d σ = Affine.Point.map (W' := E) σ.toAlgHom T - T) → c = d) :
    S.card ≤ Nat.card E.Point * Nat.card E.tateShafarevich := by
  let X := Affine.galoisRepresentation E
  have hdisc : DiscreteTopology X :=
    ⟨X.hV3.ext_iff.mpr fun _ ↦ Iff.rfl⟩
  have hz_ex : ∀ c : {c // c ∈ S}, ∃ z : cocycles.{0, 0, 0} X 1,
      inhom.{0, 0} X z = c.1 ∧ π.{0, 0, 0} X 1 z ∈ E.tateShafarevich := by
    rintro ⟨c, hcS⟩
    obtain ⟨hc_open, hc_mul, hc_tor, hc_inf, hc_fin⟩ := hS c hcS
    let cX : Field.absoluteGaloisGroup ℚ → X := c
    have hc_cont : Continuous cX := by
      refine continuous_def.mpr fun U _ ↦ ?_
      have hU : U = ⋃ p ∈ U, ({p} : Set X) := by ext; simp
      rw [hU, Set.preimage_iUnion₂]
      exact isOpen_biUnion fun p _ ↦ hc_open p
    obtain ⟨z, hz⟩ := exists_cocycles_of_crossed X cX hc_cont hc_mul
    refine ⟨z, hz, (AddSubgroup.mem_inf.mpr ⟨?_, ?_⟩)⟩
    · rw [ContinuousCohomology.mem_tateShafarevich]
      intro v
      obtain ⟨j, hcomm⟩ := lift_algClosure_commutes_gen (K := ℚ) (V := v.Completion)
      obtain ⟨P, hP⟩ := hc_inf v j
      obtain ⟨Q, hQ⟩ := local_lift E v.Completion (hdense_inf v) n c hc_tor j hcomm P hP
      exact map_π_eq_zero_of_inhom (Field.absoluteGaloisGroup.map (algebraMap ℚ v.Completion))
        z Q fun τ ↦ (congrFun hz _).trans (hQ τ)
    · rw [ContinuousCohomology.mem_tateShafarevich]
      intro v
      obtain ⟨j, hcomm⟩ := lift_algClosure_commutes_gen (K := ℚ) (V := v.adicCompletion ℚ)
      obtain ⟨P, hP⟩ := hc_fin v j
      obtain ⟨Q, hQ⟩ := local_lift E (v.adicCompletion ℚ) (v.denseRange_algebraMap ℚ)
        n c hc_tor j hcomm P hP
      exact map_π_eq_zero_of_inhom
        (Field.absoluteGaloisGroup.map (algebraMap ℚ (v.adicCompletion ℚ)))
        z Q fun τ ↦ (congrFun hz _).trans (hQ τ)
  choose zOf hz_inhom hz_sha using hz_ex
  let shaOf (c : {c // c ∈ S}) : E.tateShafarevich := ⟨π.{0, 0, 0} X 1 (zOf c), hz_sha c⟩
  let _ : Fintype E.Point := Fintype.ofFinite E.Point
  let _ : Fintype E.tateShafarevich := Fintype.ofFinite E.tateShafarevich
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_attach]
  have hpart : S.attach.card =
      ∑ s ∈ (Finset.univ : Finset E.tateShafarevich),
        (S.attach.filter fun c ↦ shaOf c = s).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := shaOf) (s := S.attach) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [hpart]
  obtain ⟨ι, hι_inj, hι_desc⟩ := rat_point_descent E
  have hfiber : ∀ s ∈ (Finset.univ : Finset E.tateShafarevich),
      (S.attach.filter fun c ↦ shaOf c = s).card ≤ Fintype.card E.Point := by
    intro s _
    set F := S.attach.filter fun c ↦ shaOf c = s
    rcases F.eq_empty_or_nonempty with hF0 | ⟨d, hdF⟩
    · rw [hF0]; simp
    · have hd_eq : shaOf d = s := (Finset.mem_filter.mp hdF).2
      have hQ_ex : ∀ c : {x // x ∈ F}, ∃ (Q : Affine.Point (E⁄(AlgebraicClosure ℚ))) (R : E.Point),
          (∀ σ, c.1.1 σ - d.1 σ = Affine.Point.map (W' := E) σ.toAlgHom Q - Q) ∧
          ι R = 2 ^ n • Q := by
        rintro ⟨c, hcF⟩
        have hc_eq : shaOf c = shaOf d := (Finset.mem_filter.mp hcF).2.trans hd_eq.symm
        have hπ0 : π.{0, 0, 0} X 1 (zOf c - zOf d) = 0 := by
          have h1 : π.{0, 0, 0} X 1 (zOf c) = π.{0, 0, 0} X 1 (zOf d) :=
            congrArg Subtype.val hc_eq
          have hsub := map_sub (ConcreteCategory.hom (π.{0, 0, 0} X 1)) (zOf c) (zOf d)
          rw [hsub, h1, sub_self]
        obtain ⟨Q, hQ⟩ := inhom_of_π_eq_zero (zOf c - zOf d) hπ0
        let Qpt : Affine.Point (E⁄(AlgebraicClosure ℚ)) := Q
        have hQ' : ∀ σ, c.1 σ - d.1 σ = Affine.Point.map (W' := E) σ.toAlgHom Qpt - Qpt := by
          intro σ
          have h2 := (inhom_sub (zOf c) (zOf d) σ).symm.trans (hQ σ)
          rw [hz_inhom c, hz_inhom d] at h2
          exact h2
        have hfix : ∀ σ : Field.absoluteGaloisGroup ℚ,
            Affine.Point.map (W' := E) σ.toAlgHom (2 ^ n • Qpt) = 2 ^ n • Qpt := by
          intro σ
          have h3 := congrArg (2 ^ n • ·) (hQ' σ)
          rw [nsmul_sub, (hS c.1 c.2).2.2.1 σ, (hS d.1 d.2).2.2.1 σ, sub_self,
            nsmul_sub, ← map_nsmul] at h3
          exact sub_eq_zero.mp h3.symm
        obtain ⟨R, hR⟩ := hι_desc (2 ^ n • Qpt) hfix
        exact ⟨Qpt, R, hQ', hR⟩
      choose QOf ROf hQOf hROf using hQ_ex
      have hinj : Function.Injective ROf := by
        intro c₁ c₂ hR12
        have h2Q : 2 ^ n • (QOf c₁ - QOf c₂) = 0 := by
          rw [nsmul_sub, ← hROf c₁, ← hROf c₂, hR12, sub_self]
        have hdiff : ∀ σ, c₁.1.1 σ - c₂.1.1 σ =
            Affine.Point.map (W' := E) σ.toAlgHom (QOf c₁ - QOf c₂) - (QOf c₁ - QOf c₂) := by
          intro σ
          have h1 := hQOf c₁ σ
          have h2 := hQOf c₂ σ
          rw [map_sub]
          calc c₁.1.1 σ - c₂.1.1 σ = (c₁.1.1 σ - d.1 σ) - (c₂.1.1 σ - d.1 σ) := by abel
            _ = (Affine.Point.map (W' := E) σ.toAlgHom (QOf c₁) - QOf c₁) -
                  (Affine.Point.map (W' := E) σ.toAlgHom (QOf c₂) - QOf c₂) := by rw [h1, h2]
            _ = _ := by abel
        have heq_fn : c₁.1.1 = c₂.1.1 :=
          hsep c₁.1.1 c₁.1.2 c₂.1.1 c₂.1.2 ⟨QOf c₁ - QOf c₂, h2Q, hdiff⟩
        exact Subtype.ext (Subtype.ext heq_fn)
      have hcard := Fintype.card_le_of_injective ROf hinj
      simpa [Fintype.card_coe] using hcard
  calc ∑ s ∈ (Finset.univ : Finset E.tateShafarevich),
          (S.attach.filter fun c ↦ shaOf c = s).card
      ≤ ∑ _s ∈ (Finset.univ : Finset E.tateShafarevich), Fintype.card E.Point :=
        Finset.sum_le_sum hfiber
    _ = Fintype.card E.tateShafarevich * Fintype.card E.Point := by
        simp
    _ = Fintype.card E.Point * Fintype.card E.tateShafarevich := mul_comm _ _

end KummerFiberBound

end

end KummerSelmerMain

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1.H2 :=
  KummerSelmerMain.selmer_card_le_mul
    KummerLocalDiv.local_alg_coboundary_of_torsion
    KummerLocalDiv.denseRange_inf
