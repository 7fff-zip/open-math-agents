import OMAStatements.S_mo_373121
import Mathlib

open scoped BigOperators
open OMA.S_mo_373121

namespace OMA.P_mo_373121

private theorem massPos {m : ℕ} {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (x : Fin m → Bool) : 0 < mass p x := by
  apply Finset.prod_pos
  intro i _
  cases h : x i
  · simpa [weight, h] using sub_pos.mpr hp.2
  · simpa [weight, h] using hp.1

private theorem massTotal (m : ℕ) (p : ℝ) : ∑ x : Fin m → Bool, mass p x = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) => weight p b)]
  simp [weight]

private theorem ratioTotal (m : ℕ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1 / 4) :
    (∑ x : Fin m → Bool, mass (1 / 2) x ^ 2 / mass (1 / 2 + t) x) =
      ((1 - 4 * t ^ 2)⁻¹) ^ m := by
  have hw : (∑ b : Bool, weight (1 / 2) b ^ 2 / weight (1 / 2 + t) b) =
      (1 - 4 * t ^ 2)⁻¹ := by
    let a : ℝ := 1 / 2 + t
    let b : ℝ := 1 - a
    have ha : a ≠ 0 := by dsimp [a]; linarith
    have hb : b ≠ 0 := by dsimp [b, a]; linarith
    have hc : 1 - 4 * t ^ 2 ≠ 0 := by nlinarith
    rw [Fintype.sum_bool]
    change (1 / 2 : ℝ) ^ 2 / a + (1 - 1 / 2) ^ 2 / b = _
    rw [inv_eq_one_div, div_add_div _ _ ha hb]
    apply (div_eq_div_iff (mul_ne_zero ha hb) hc).mpr
    dsimp [a, b]
    ring
  simp only [mass, ← Finset.prod_pow, ← Finset.prod_div_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) =>
    weight (1 / 2) b ^ 2 / weight (1 / 2 + t) b)]
  simp only [hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem testing {α : Type*} [Fintype α] (A : Finset α) (w₀ w₁ : α → ℝ)
    (h₁ : ∀ a, 0 < w₁ a) :
    (∑ a ∈ A, w₀ a) ^ 2 ≤
      (∑ a ∈ A, w₁ a) * ∑ a, w₀ a ^ 2 / w₁ a := by
  let f : α → ℝ := fun a => √(w₁ a)
  let g : α → ℝ := fun a => w₀ a / f a
  have hf a : f a ^ 2 = w₁ a := Real.sq_sqrt (h₁ a).le
  have hfg a : f a * g a = w₀ a := by
    have h : f a ≠ 0 := (Real.sqrt_pos.2 (h₁ a)).ne'
    dsimp [g]
    field_simp
  have hg a : g a ^ 2 = w₀ a ^ 2 / w₁ a := by
    simp only [g, div_pow, hf]
  calc
    _ ≤ (∑ a ∈ A, w₁ a) * ∑ a ∈ A, w₀ a ^ 2 / w₁ a := by
      simpa only [hfg, hf, hg] using Finset.sum_mul_sq_le_sq_mul_sq A f g
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun a _ => (h₁ a).le))
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => div_nonneg (sq_nonneg _) (h₁ a).le)

theorem main : ∀ (m : ℕ) (estimate : (Fin m → Bool) × (Fin m → Bool) → ℝ) (ε δ : ℝ),
    0 < ε → ε ≤ 1 / 4 → 0 < δ → δ ≤ 1 / 4 →
    (∀ p q : ℝ, p ∈ Set.Icc 0 1 → q ∈ Set.Icc 0 1 →
      1 - δ ≤ success estimate ε p q) →
    Real.log ((1 - δ) ^ 2 / δ) ≤ 128 * (m : ℝ) * ε ^ 4 := by
  classical
  intro m estimate ε δ hε hε' hδ hδ' hsuccess
  let t : ℝ := 4 * ε ^ 2
  let p₀ : ℝ := 1 / 2
  let p₁ : ℝ := p₀ + t
  let q : ℝ := 1 / 8
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 / 4 := by dsimp [t]; nlinarith
  have hp₀ : p₀ ∈ Set.Ioo 0 1 := by constructor <;> norm_num [p₀]
  have hp₁ : p₁ ∈ Set.Ioo 0 1 := by constructor <;> dsimp [p₁, p₀] <;> linarith
  have hq : q ∈ Set.Ioo 0 1 := by constructor <;> norm_num [q]
  let A := Finset.univ.filter (fun s => |estimate s - (p₀ - q) ^ 2| < ε ^ 2)
  let B := Finset.univ.filter (fun s => |estimate s - (p₁ - q) ^ 2| < ε ^ 2)
  have hA : 1 - δ ≤ ∑ a ∈ A, jointMass p₀ q a :=
    hsuccess _ _ (Set.Ioo_subset_Icc_self hp₀) (Set.Ioo_subset_Icc_self hq)
  have hB : 1 - δ ≤ ∑ a ∈ B, jointMass p₁ q a :=
    hsuccess _ _ (Set.Ioo_subset_Icc_self hp₁) (Set.Ioo_subset_Icc_self hq)
  have hSep : 2 * ε ^ 2 ≤ (p₁ - q) ^ 2 - (p₀ - q) ^ 2 := by
    dsimp [p₁, p₀, q]
    nlinarith [sq_nonneg t, show t = 4 * ε ^ 2 from rfl]
  have hDisj : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    have ha' := abs_lt.mp (Finset.mem_filter.mp ha).2
    have hb' := abs_lt.mp (Finset.mem_filter.mp hb).2
    linarith [ha'.2, hb'.1]
  have hPositive (a : (Fin m → Bool) × (Fin m → Bool)) : 0 < jointMass p₁ q a :=
    mul_pos (massPos hp₁ a.1) (massPos hq a.2)
  have hTotal : ∑ a, jointMass (m := m) p₁ q a = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [jointMass, ← Finset.mul_sum, massTotal, mul_one]
  have hSmall : (∑ a ∈ A, jointMass p₁ q a) ≤ δ := by
    have hUnion := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ (A ∪ B)) (fun a _ _ => (hPositive a).le)
    rw [Finset.sum_union hDisj, hTotal] at hUnion
    linarith
  let r : ℝ := (1 - 4 * t ^ 2)⁻¹
  have hrDen : 0 < 1 - 4 * t ^ 2 := by nlinarith
  have hr : 0 < r := inv_pos.2 hrDen
  have hRatio : (∑ a, jointMass (m := m) p₀ q a ^ 2 / jointMass p₁ q a) = r ^ m := by
    rw [Fintype.sum_prod_type]
    have hTerm (x y : Fin m → Bool) :
        jointMass p₀ q (x, y) ^ 2 / jointMass p₁ q (x, y) =
          (mass p₀ x ^ 2 / mass p₁ x) * mass q y := by
      have hqx := (massPos hq y).ne'
      have hpx := (massPos hp₁ x).ne'
      simp only [jointMass]
      field_simp
    simp only [hTerm, ← Finset.mul_sum, massTotal, mul_one]
    exact ratioTotal m t ht ht'
  have hTest := testing A (jointMass p₀ q) (jointMass p₁ q) hPositive
  rw [hRatio] at hTest
  have hL : (1 - δ) ^ 2 ≤ δ * r ^ m := calc
    _ ≤ (∑ a ∈ A, jointMass p₀ q a) ^ 2 := by
      gcongr
      linarith
    _ ≤ _ := hTest
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (pow_nonneg hr.le _)
  have hDiv : (1 - δ) ^ 2 / δ ≤ r ^ m := by
    apply (div_le_iff₀ hδ).mpr
    simpa only [mul_comm] using hL
  have hLog := Real.log_le_log (div_pos (sq_pos_of_ne_zero (by linarith)) hδ) hDiv
  rw [Real.log_pow] at hLog
  have hrSmall : r - 1 ≤ 8 * t ^ 2 := by
    dsimp [r]
    rw [inv_eq_one_div, div_sub_one hrDen.ne']
    apply (div_le_iff₀ hrDen).mpr
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 4 * t ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 4 * t ^ 2 - 1 / 2 by linarith)]
  calc
    _ ≤ (m : ℝ) * Real.log r := hLog
    _ ≤ (m : ℝ) * (8 * t ^ 2) :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hr).trans hrSmall) (by positivity)
    _ = _ := by simp only [t]; ring

end OMA.P_mo_373121

theorem OMA.solution : type_of% @OMA.S_mo_373121.main :=
  OMA.P_mo_373121.main
