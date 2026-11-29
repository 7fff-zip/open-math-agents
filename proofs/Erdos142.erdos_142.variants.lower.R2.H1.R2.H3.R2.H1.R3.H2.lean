import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R3
import Mathlib

namespace OMA.P_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R3_H2

open Finset
open scoped BigOperators

section CharProps

variable {p : ℕ} [Fact p.Prime]

private noncomputable def eChar (a : ZMod p) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ))

private lemma eChar_zero : eChar (p := p) 0 = 1 := by
  simp [eChar]

private lemma eChar_add (a b : ZMod p) : eChar (a + b) = eChar a * eChar b := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hval : (a + b).val = (a.val + b.val) % p := ZMod.val_add a b
  have hdiv : (a.val + b.val) % p + p * ((a.val + b.val) / p) = a.val + b.val :=
    Nat.mod_add_div (a.val + b.val) p
  set q : ℕ := (a.val + b.val) / p
  have hcast : (((a + b).val : ℕ) : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) - (q : ℂ) * (p : ℂ) := by
    have h1 : (((a + b).val : ℕ) : ℂ) + (p : ℂ) * (q : ℂ) = ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
      rw [hval]
      exact_mod_cast hdiv
    linear_combination h1
  unfold eChar
  rw [← Complex.exp_add]
  have hexp_eq :
      2 * (Real.pi : ℂ) * Complex.I * (((a + b).val : ℕ) : ℂ) / (p : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((b.val : ℕ) : ℂ) / (p : ℂ)) +
          ((-q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    rw [hcast]
    push_cast
    field_simp [hp]
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma eChar_mul_neg (a : ZMod p) : eChar a * eChar (-a) = 1 := by
  rw [← eChar_add, add_neg_cancel, eChar_zero]

private lemma eChar_conj (a : ZMod p) : starRingEnd ℂ (eChar a) = eChar (-a) := by
  have hnorm : ‖eChar a‖ = 1 := by
    unfold eChar
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) =
        ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hmul : eChar a * starRingEnd ℂ (eChar a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hne : eChar a ≠ 0 := Complex.exp_ne_zero _
  exact mul_left_cancel₀ hne (hmul.trans (eChar_mul_neg a).symm)

private lemma eChar_norm (a : ZMod p) : ‖eChar a‖ = 1 := by
  unfold eChar
  have harg : 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma eChar_ne_one {a : ZMod p} (ha : a ≠ 0) : eChar a ≠ 1 := by
  unfold eChar
  intro h1
  rw [Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero (by norm_num)
      exact_mod_cast hpi.ne'
    · exact Complex.I_ne_zero
  have hdiv : ((a.val : ℕ) : ℂ) / (p : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2piI
    calc 2 * (Real.pi : ℂ) * Complex.I * (((a.val : ℕ) : ℂ) / (p : ℂ))
        = 2 * (Real.pi : ℂ) * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) := by ring
  have hreal : (a.val : ℝ) / (p : ℝ) = (n : ℝ) := by
    have h1 : (((a.val : ℝ) / (p : ℝ) : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      push_cast; exact hdiv
    exact Complex.ofReal_injective h1
  have ha_pos : 0 < a.val := by
    by_contra h0
    have hz : a.val = 0 := by omega
    exact ha ((ZMod.val_eq_zero a).mp hz)
  have ha_lt : a.val < p := a.val_lt
  have h0lt : (0 : ℝ) < (n : ℝ) := by rw [← hreal]; positivity
  have hlt1 : (n : ℝ) < 1 := by
    rw [← hreal, div_lt_one hp_pos]
    exact_mod_cast ha_lt
  have hn0 : (0 : ℤ) < n := by exact_mod_cast h0lt
  have hn1 : n < 1 := by exact_mod_cast hlt1
  omega

private lemma sum_eChar_mul (k : ZMod p) :
    (∑ r : ZMod p, eChar (k * r)) = if k = 0 then (p : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [eChar_zero, ZMod.card]
  · have hshift : eChar k * (∑ r : ZMod p, eChar (k * r)) = ∑ r : ZMod p, eChar (k * r) := by
      rw [Finset.mul_sum]
      have h1 : ∀ r : ZMod p, eChar k * eChar (k * r) = eChar (k * (r + 1)) := fun r => by
        rw [← eChar_add]; congr 1; ring
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod p)) (fun r => eChar (k * r))
    have hmul0 : (eChar k - 1) * (∑ r : ZMod p, eChar (k * r)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr (eChar_ne_one hk))

private lemma norm_sq_sum_eChar (g : ZMod p → ℝ) (r : ZMod p) :
    ((‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod p, ∑ y : ZMod p, ((g x * g y : ℝ) : ℂ) * eChar ((x - y) * r) := by
  set S := ∑ x : ZMod p, (g x : ℂ) * eChar (x * r)
  have hsq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsq]
  simp only [S, map_sum, map_mul, Complex.conj_ofReal, eChar_conj]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hsub : x * r + -(y * r) = (x - y) * r := by ring
  calc (g x : ℂ) * eChar (x * r) * ((g y : ℂ) * eChar (-(y * r)))
      = ((g x * g y : ℝ) : ℂ) * (eChar (x * r) * eChar (-(y * r))) := by push_cast; ring
    _ = ((g x * g y : ℝ) : ℂ) * eChar ((x - y) * r) := by rw [← eChar_add, hsub]

private lemma parseval_eChar (g : ZMod p → ℝ) :
    (∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2) =
      (p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 := by
  have hC : ((∑ r : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * eChar (x * r)‖ ^ 2 : ℝ) : ℂ) =
      (((p : ℝ) * ∑ x : ZMod p, (g x) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_sq_sum_eChar]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    have hinner : ∀ x y : ZMod p,
        (∑ r : ZMod p, ((g x * g y : ℝ) : ℂ) * eChar ((x - y) * r)) =
          if x = y then ((g x * g x : ℝ) : ℂ) * (p : ℂ) else 0 := fun x y => by
      rw [← Finset.mul_sum, sum_eChar_mul]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
        simp [hxy, hne]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul]
    push_cast
    rw [mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by ring
  exact_mod_cast hC

private lemma sum_shift (a : ZMod p) {β : Type*} [AddCommMonoid β] (φ : ZMod p → β) :
    ∑ x : ZMod p, φ (x + a) = ∑ x : ZMod p, φ x :=
  Equiv.sum_comp (Equiv.addRight a) φ

end CharProps

private lemma gowers_additive_energy_eta :
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p),
      (∀ x, |f x| ≤ 1) → 0 < η →
      (p : ℝ) ^ 3 * η ≤ ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      (p : ℝ) ^ 3 * η ^ 4 ≤
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
            ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
  intro p _ f η ξ hf hη hbias
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let W : ZMod p → ZMod p → ℝ := fun d r =>
    ‖∑ v : ZMod p, ((f v * f (v + d) : ℝ) : ℂ) * eChar (v * r)‖ ^ 2
  let S : ℝ := ∑ h : ZMod p, W h (ξ h)
  have hS_ge : (p : ℝ) ^ 3 * η ≤ S := hbias
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun h _ => sq_nonneg _
  -- Step 1: First Cauchy-Schwarz over (x, k)
  -- Express S = ∑ x, ∑ k, f x * f (x + k) * (∑ h, f (x+h) * f (x+k+h) * eChar (-k * ξ h))
  have hS_rew : (S : ℂ) =
      ∑ x : ZMod p, ∑ k : ZMod p,
        ((f x * f (x + k) : ℝ) : ℂ) *
          (∑ h : ZMod p, ((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar ((-k) * ξ h)) := by
    dsimp only [S, W]
    rw [Complex.ofReal_sum]
    simp_rw [norm_sq_sum_eChar]
    have hshift_y : ∀ h x : ZMod p,
        (∑ y : ZMod p, ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar ((x - y) * ξ h)) =
          ∑ k : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) *
            (((f (x + h) * f (x + k + h) : ℝ) : ℂ) * eChar ((-k) * ξ h)) := by
      intro h x
      rw [← sum_shift x (fun y => ((f x * f (x + h) * (f y * f (y + h)) : ℝ) : ℂ) * eChar ((x - y) * ξ h))]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : x - (k + x) = -k := by ring
      have h2 : k + x = x + k := by ring
      rw [h1, h2]
      push_cast; ring
    simp_rw [hshift_y]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  let A : ZMod p × ZMod p → ℂ := fun q =>
    ∑ h : ZMod p, ((f (q.1 + h) * f (q.1 + q.2 + h) : ℝ) : ℂ) * eChar ((-q.2) * ξ h)
  have hstep1 : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ q : ZMod p × ZMod p, ‖A q‖ ^ 2 := by
    have hSn : S ≤ ∑ q : ZMod p × ZMod p, ‖A q‖ := by
      have h1 : ‖(S : ℂ)‖ ≤ ∑ q : ZMod p × ZMod p, ‖((f q.1 * f (q.1 + q.2) : ℝ) : ℂ) * A q‖ := by
        rw [hS_rew, ← Fintype.sum_prod_type']
        exact norm_sum_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nonneg] at h1
      refine h1.trans (Finset.sum_le_sum fun q _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      have hff : |f q.1| * |f (q.1 + q.2)| ≤ 1 := by
        nlinarith [hf q.1, hf (q.1 + q.2), abs_nonneg (f q.1), abs_nonneg (f (q.1 + q.2))]
      nlinarith [norm_nonneg (A q)]
    have hsq1 : S ^ 2 ≤ (∑ q : ZMod p × ZMod p, ‖A q‖) ^ 2 :=
      pow_le_pow_left₀ hS_nonneg hSn 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
      (fun _ => (1 : ℝ)) (fun q => ‖A q‖)
    have hcard : (∑ _q : ZMod p × ZMod p, (1 : ℝ) ^ 2) = (p : ℝ) ^ 2 := by
      simp [ZMod.card]; ring
    rw [hcard] at hcs
    have hcs' : (∑ q : ZMod p × ZMod p, ‖A q‖) ^ 2 ≤ (p : ℝ) ^ 2 * ∑ q : ZMod p × ZMod p, ‖A q‖ ^ 2 := by
      simpa using hcs
    exact hsq1.trans hcs'
  -- Step 2: Expand ∑ q, ‖A q‖^2 = ∑ h1, ∑ h2, W (h2 - h1) (ξ h2 - ξ h1)
  have hexpandA : (∑ q : ZMod p × ZMod p, ‖A q‖ ^ 2) =
      ∑ h1 : ZMod p, ∑ h2 : ZMod p, W (h2 - h1) (ξ h2 - ξ h1) := by
    have hC : ((∑ q : ZMod p × ZMod p, ‖A q‖ ^ 2 : ℝ) : ℂ) =
        ((∑ h1 : ZMod p, ∑ h2 : ZMod p, W (h2 - h1) (ξ h2 - ξ h1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Fintype.sum_prod_type]
      have hterm : ∀ x k : ZMod p, ((‖A (x, k)‖ ^ 2 : ℝ) : ℂ) =
          ∑ h1 : ZMod p, ∑ h2 : ZMod p,
            ((f (x + h1) * f (x + k + h1) * (f (x + h2) * f (x + k + h2)) : ℝ) : ℂ) *
              eChar (k * (ξ h2 - ξ h1)) := fun x k => by
        have hsq : ((‖A (x, k)‖ ^ 2 : ℝ) : ℂ) = A (x, k) * starRingEnd ℂ (A (x, k)) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hsq]
        simp only [A, map_sum, map_mul, Complex.conj_ofReal, eChar_conj]
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun h1 _ => Finset.sum_congr rfl fun h2 _ => ?_
        have he : (-k) * ξ h1 + -((-k) * ξ h2) = k * (ξ h2 - ξ h1) := by ring
        calc ((f (x + h1) * f (x + k + h1) : ℝ) : ℂ) * eChar ((-k) * ξ h1) *
              (((f (x + h2) * f (x + k + h2) : ℝ) : ℂ) * eChar (-((-k) * ξ h2)))
            = ((f (x + h1) * f (x + k + h1) * (f (x + h2) * f (x + k + h2)) : ℝ) : ℂ) *
                (eChar ((-k) * ξ h1) * eChar (-((-k) * ξ h2))) := by push_cast; ring
          _ = _ := by rw [← eChar_add, he]
      simp_rw [hterm]
      -- Swap (x, k) inside (h1, h2)
      conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext h1; arg 2; ext x; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext h1; rw [Finset.sum_comm]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun h2 _ => ?_
      dsimp only [W]
      rw [norm_sq_sum_eChar]
      have hinner_eq : ∀ x : ZMod p,
          (∑ k : ZMod p, ((f (x + h1) * f (x + k + h1) * (f (x + h2) * f (x + k + h2)) : ℝ) : ℂ) *
            eChar (k * (ξ h2 - ξ h1))) =
          ∑ k : ZMod p, ((f (x + h1) * f (x + h1 + (h2 - h1)) * (f (x + h1 + k) * f (x + h1 + k + (h2 - h1))) : ℝ) : ℂ) *
            eChar (k * (ξ h2 - ξ h1)) := fun x => by
        refine Finset.sum_congr rfl fun k _ => ?_
        have a1 : x + k + h1 = x + h1 + k := by ring
        have a2 : x + h2 = x + h1 + (h2 - h1) := by ring
        have a3 : x + k + h2 = x + h1 + k + (h2 - h1) := by ring
        rw [a1, a2, a3]
        push_cast; ring
      simp_rw [hinner_eq]
      rw [sum_shift h1 (fun v => ∑ k : ZMod p,
        ((f v * f (v + (h2 - h1)) * (f (v + k) * f (v + k + (h2 - h1))) : ℝ) : ℂ) *
          eChar (k * (ξ h2 - ξ h1)))]
      have hrew_k : ∀ v : ZMod p,
          (∑ k : ZMod p, ((f v * f (v + (h2 - h1)) * (f (v + k) * f (v + k + (h2 - h1))) : ℝ) : ℂ) *
            eChar (k * (ξ h2 - ξ h1))) =
          ∑ w : ZMod p, ((f v * f (v + (h2 - h1)) * (f w * f (w + (h2 - h1))) : ℝ) : ℂ) *
            eChar ((w - v) * (ξ h2 - ξ h1)) := fun v => by
        rw [← sum_shift v (fun w => ((f v * f (v + (h2 - h1)) * (f w * f (w + (h2 - h1))) : ℝ) : ℂ) *
          eChar ((w - v) * (ξ h2 - ξ h1)))]
        refine Finset.sum_congr rfl fun k _ => ?_
        have b1 : k + v = v + k := by ring
        have b2 : v + k - v = k := by ring
        rw [b1, b2]
      simp_rw [hrew_k]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
      push_cast; ring
    exact_mod_cast hC
  -- Step 3: Group by (d, r) = (h2 - h1, ξ h2 - ξ h1) and apply Cauchy-Schwarz
  let gmap : ZMod p × ZMod p → ZMod p × ZMod p := fun q => (q.2 - q.1, ξ q.2 - ξ q.1)
  let N : ZMod p × ZMod p → ℝ := fun dr =>
    (((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q => gmap q = dr)).card : ℝ)
  have hgroup : (∑ h1 : ZMod p, ∑ h2 : ZMod p, W (h2 - h1) (ξ h2 - ξ h1)) =
      ∑ dr : ZMod p × ZMod p, N dr * W dr.1 dr.2 := by
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (ZMod p × ZMod p)))
      (t := (Finset.univ : Finset (ZMod p × ZMod p))) (g := gmap) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun dr _ => ?_
    have hconst : ∀ q ∈ (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q => gmap q = dr),
        W (q.2 - q.1) (ξ q.2 - ξ q.1) = W dr.1 dr.2 := by
      intro q hq
      have heq : gmap q = dr := (Finset.mem_filter.mp hq).2
      have h1 : q.2 - q.1 = dr.1 := congr_arg Prod.fst heq
      have h2 : ξ q.2 - ξ q.1 = dr.2 := congr_arg Prod.snd heq
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcs2 : (∑ dr : ZMod p × ZMod p, N dr * W dr.1 dr.2) ^ 2 ≤
      (∑ dr : ZMod p × ZMod p, (N dr) ^ 2) * (∑ dr : ZMod p × ZMod p, (W dr.1 dr.2) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ N (fun dr => W dr.1 dr.2)
  -- Step 4: Identify ∑ dr, (N dr)^2 with additive energy E
  let Eset : Finset (ZMod p × ZMod p × ZMod p × ZMod p) :=
    Finset.univ.filter (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
      ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)
  have hE_eq : (∑ dr : ZMod p × ZMod p, (N dr) ^ 2) = (Eset.card : ℝ) := by
    have hnat : (∑ dr : ZMod p × ZMod p,
        ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q => gmap q = dr)).card ^ 2) = Eset.card := by
      let fib : ZMod p × ZMod p → Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p)) := fun dr =>
        let F := (Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q => gmap q = dr)
        F ×ˢ F
      have hcard_sq : ∀ dr : ZMod p × ZMod p,
          ((Finset.univ : Finset (ZMod p × ZMod p)).filter (fun q => gmap q = dr)).card ^ 2 = (fib dr).card := by
        intro dr; simp [fib, sq]
      simp_rw [hcard_sq]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (ZMod p × ZMod p))) fib := by
        intro dr1 _ dr2 _ hne
        change Disjoint (fib dr1) (fib dr2)
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : gmap x.1 = dr1 := (Finset.mem_filter.mp (Finset.mem_product.mp hx1).1).2
        have h2 : gmap x.1 = dr2 := (Finset.mem_filter.mp (Finset.mem_product.mp hx2).1).2
        exact hne (h1.symm.trans h2)
      rw [← Finset.card_biUnion hdisj]
      refine Finset.card_bij (fun x _ => (x.1.2, x.2.1, x.1.1, x.2.2)) ?_ ?_ ?_
      · intro x hx
        obtain ⟨dr, _, hxdr⟩ := Finset.mem_biUnion.mp hx
        have h1 : gmap x.1 = dr := (Finset.mem_filter.mp (Finset.mem_product.mp hxdr).1).2
        have h2 : gmap x.2 = dr := (Finset.mem_filter.mp (Finset.mem_product.mp hxdr).2).2
        have heq := h1.trans h2.symm
        have ha : x.1.2 - x.1.1 = x.2.2 - x.2.1 := congr_arg Prod.fst heq
        have hb : ξ x.1.2 - ξ x.1.1 = ξ x.2.2 - ξ x.2.1 := congr_arg Prod.snd heq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · linear_combination ha
        · linear_combination hb
      · intro x _ y _ hxy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨h1, h2, h3, h4⟩ := hxy
        exact Prod.ext (Prod.ext h3 h1) (Prod.ext h2 h4)
      · intro q hq
        obtain ⟨_, hqa, hqb⟩ := Finset.mem_filter.mp hq
        refine ⟨((q.2.2.1, q.1), (q.2.1, q.2.2.2)), ?_, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨(q.1 - q.2.2.1, ξ q.1 - ξ q.2.2.1), Finset.mem_univ _, ?_⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        refine Prod.ext ?_ ?_
        · linear_combination -hqa
        · linear_combination -hqb
    rw [← hnat]
    push_cast
    rfl
  -- Step 5: Bound ∑ dr, (W dr.1 dr.2)^2 ≤ p^5 via Parseval + pointwise W ≤ p^2
  have hW_bound : (∑ dr : ZMod p × ZMod p, (W dr.1 dr.2) ^ 2) ≤ (p : ℝ) ^ 5 := by
    rw [Fintype.sum_prod_type]
    have hpt : ∀ d r : ZMod p, W d r ≤ (p : ℝ) ^ 2 := fun d r => by
      dsimp only [W]
      have hnorm : ‖∑ v : ZMod p, ((f v * f (v + d) : ℝ) : ℂ) * eChar (v * r)‖ ≤ (p : ℝ) := by
        calc ‖∑ v : ZMod p, ((f v * f (v + d) : ℝ) : ℂ) * eChar (v * r)‖
            ≤ ∑ v : ZMod p, ‖((f v * f (v + d) : ℝ) : ℂ) * eChar (v * r)‖ := norm_sum_le _ _
          _ ≤ ∑ _v : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [norm_mul, eChar_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
              nlinarith [hf v, hf (v + d), abs_nonneg (f v), abs_nonneg (f (v + d))]
          _ = (p : ℝ) := by simp [ZMod.card]
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hparseval : ∀ d : ZMod p, (∑ r : ZMod p, W d r) ≤ (p : ℝ) ^ 2 := fun d => by
      dsimp only [W]
      rw [parseval_eChar (fun v => f v * f (v + d))]
      have hsum : (∑ v : ZMod p, (f v * f (v + d)) ^ 2) ≤ (p : ℝ) := by
        calc (∑ v : ZMod p, (f v * f (v + d)) ^ 2)
            ≤ ∑ _v : ZMod p, (1 : ℝ) := by
              refine Finset.sum_le_sum fun v _ => ?_
              have h1 : |f v| ^ 2 ≤ 1 := by nlinarith [hf v, abs_nonneg (f v)]
              have h2 : |f (v + d)| ^ 2 ≤ 1 := by nlinarith [hf (v + d), abs_nonneg (f (v + d))]
              rw [sq_abs] at h1 h2
              nlinarith [sq_nonneg (f v), sq_nonneg (f (v + d))]
          _ = (p : ℝ) := by simp [ZMod.card]
      nlinarith
    have hinner : ∀ d : ZMod p, (∑ r : ZMod p, (W d r) ^ 2) ≤ (p : ℝ) ^ 4 := fun d => by
      calc (∑ r : ZMod p, (W d r) ^ 2)
          ≤ ∑ r : ZMod p, (p : ℝ) ^ 2 * W d r := by
            refine Finset.sum_le_sum fun r _ => ?_
            have h0 : 0 ≤ W d r := sq_nonneg _
            nlinarith [hpt d r]
        _ = (p : ℝ) ^ 2 * ∑ r : ZMod p, W d r := (Finset.mul_sum _ _ _).symm
        _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (hparseval d) (sq_nonneg _)
        _ = (p : ℝ) ^ 4 := by ring
    calc (∑ d : ZMod p, ∑ r : ZMod p, (W d r) ^ 2)
        ≤ ∑ _d : ZMod p, (p : ℝ) ^ 4 := Finset.sum_le_sum fun d _ => hinner d
      _ = (p : ℝ) ^ 5 := by simp [ZMod.card]; ring
  -- Step 6: Combine all bounds
  have hS4_le : S ^ 4 ≤ (p : ℝ) ^ 9 * (Eset.card : ℝ) := by
    have h1 : S ^ 2 ≤ (p : ℝ) ^ 2 * ∑ dr : ZMod p × ZMod p, N dr * W dr.1 dr.2 := by
      rwa [hexpandA, hgroup] at hstep1
    have h2 : (S ^ 2) ^ 2 ≤ ((p : ℝ) ^ 2 * ∑ dr : ZMod p × ZMod p, N dr * W dr.1 dr.2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg S) h1 2
    have hE_nonneg : (0 : ℝ) ≤ (Eset.card : ℝ) := Nat.cast_nonneg _
    rw [hE_eq] at hcs2
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 2 * ∑ dr : ZMod p × ZMod p, N dr * W dr.1 dr.2) ^ 2 := h2
      _ = (p : ℝ) ^ 4 * (∑ dr : ZMod p × ZMod p, N dr * W dr.1 dr.2) ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 4 * ((Eset.card : ℝ) * ∑ dr : ZMod p × ZMod p, (W dr.1 dr.2) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs2 (by positivity)
      _ ≤ (p : ℝ) ^ 4 * ((Eset.card : ℝ) * (p : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW_bound hE_nonneg) (by positivity)
      _ = (p : ℝ) ^ 9 * (Eset.card : ℝ) := by ring
  have hS4_ge : (p : ℝ) ^ 12 * η ^ 4 ≤ S ^ 4 := by
    have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ 3 * η) hS_ge 4
    calc (p : ℝ) ^ 12 * η ^ 4 = ((p : ℝ) ^ 3 * η) ^ 4 := by ring
      _ ≤ S ^ 4 := hpow
  have hcomb : (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) ≤ (p : ℝ) ^ 9 * (Eset.card : ℝ) := by
    linarith [show (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) = (p : ℝ) ^ 12 * η ^ 4 by ring]
  exact le_of_mul_le_mul_left hcomb (by positivity : (0 : ℝ) < (p : ℝ) ^ 9)


theorem gowers_energy_c1k1 :
    ∃ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ ∧
      ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
        (∀ x, |f x| ≤ 1) → 0 < α →
        ∀ ξ : ZMod p → ZMod p,
          (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
            ∑ h : ZMod p,
              ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
          c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
                ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ) := by
  refine ⟨(1 / 8 : ℝ) ^ 32, 128, by positivity, fun p _ f α hf hα ξ hbias => ?_⟩
  have hη : (0 : ℝ) < (α ^ 4 / 8) ^ 8 := by positivity
  have h := gowers_additive_energy_eta p f ((α ^ 4 / 8) ^ 8) ξ hf hη hbias
  have heq : (1 / 8 : ℝ) ^ 32 * α ^ 128 * (p : ℝ) ^ 3 = (p : ℝ) ^ 3 * ((α ^ 4 / 8) ^ 8) ^ 4 := by ring
  rw [heq]
  exact h


end OMA.P_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R3_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R3.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R3_H2.gowers_energy_c1k1
