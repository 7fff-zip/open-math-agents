import OMAStatements.S_mo_212017
import Mathlib

namespace MO212017

open OMA.S_mo_212017 MonoidAlgebra

abbrev Z := Multiplicative ℤ

/-- The parity character `k ↦ (-1)^k`. -/
noncomputable def χ : Z →* ℝ where
  toFun x := (-1 : ℝ) ^ (Multiplicative.toAdd x)
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

noncomputable def φ : MonoidAlgebra ℝ Z →ₐ[ℝ] ℝ := MonoidAlgebra.lift ℝ ℝ Z χ

/-- The simple random walk step distribution `(δ₁ + δ₋₁)/2`. -/
noncomputable def μ : MonoidAlgebra ℝ Z :=
  single (Multiplicative.ofAdd 1) (1 / 2) + single (Multiplicative.ofAdd (-1)) (1 / 2)

lemma χ_abs (x : Z) : |χ x| = 1 := by
  show |(-1 : ℝ) ^ (Multiplicative.toAdd x)| = 1
  rw [abs_zpow, abs_neg, abs_one, one_zpow]

lemma abs_φ_le (f : MonoidAlgebra ℝ Z) : |φ f| ≤ l1 f := by
  rw [φ, MonoidAlgebra.lift_apply, l1, Finsupp.sum, Finsupp.sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_eq_mul, abs_mul, χ_abs, mul_one]

lemma φ_μ : φ μ = -1 := by
  rw [μ, map_add, φ, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
  show (1 / 2 : ℝ) • (-1 : ℝ) ^ (1 : ℤ) + (1 / 2 : ℝ) • (-1 : ℝ) ^ (-1 : ℤ) = -1
  norm_num

lemma l1_ge (n : ℕ) :
    2 ≤ l1 (MonoidAlgebra.of ℝ Z (Multiplicative.ofAdd 1) * μ ^ n - μ ^ n) := by
  have h := abs_φ_le (MonoidAlgebra.of ℝ Z (Multiplicative.ofAdd 1) * μ ^ n - μ ^ n)
  have e : φ (MonoidAlgebra.of ℝ Z (Multiplicative.ofAdd 1) * μ ^ n - μ ^ n) = -2 * (-1) ^ n := by
    rw [map_sub, map_mul, map_pow, φ_μ, φ, MonoidAlgebra.lift_of]
    show (-1 : ℝ) ^ (1 : ℤ) * (-1) ^ n - (-1) ^ n = -2 * (-1) ^ n
    ring
  have h2 : |(-2 : ℝ) * (-1) ^ n| = 2 := by
    rw [abs_mul, abs_pow]; norm_num
  rw [e, h2] at h
  exact h

lemma μ_nonneg (x : Z) : 0 ≤ μ.coeff x := by
  simp only [μ, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Finsupp.coe_add,
    Pi.add_apply, Finsupp.single_apply]
  split_ifs <;> norm_num

lemma μ_mass : (μ.coeff.sum fun _ v => v) = 1 := by
  have h : (μ.coeff.sum fun _ v => v) = MonoidAlgebra.lift ℝ ℝ Z 1 μ := by
    rw [MonoidAlgebra.lift_apply]
    simp
  rw [h, μ, map_add, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single]
  simp only [MonoidHom.one_apply, smul_eq_mul, mul_one]
  norm_num

theorem disproof : ¬ (type_of% @OMA.S_mo_212017.main) := by
  intro h
  have ht := h Z Group.fg_of_mul_group_fg μ μ_nonneg μ_mass (Multiplicative.ofAdd 1)
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  obtain ⟨n, hn⟩ := hev
  have := l1_ge n
  linarith

end MO212017

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212017.main) := MO212017.disproof
