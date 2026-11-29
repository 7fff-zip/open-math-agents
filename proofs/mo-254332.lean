import OMAStatements.S_mo_254332
import Mathlib

open Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_254332.main := by
  intro L hL
  let Q (n : ℕ) : Polynomial ℝ :=
    ∏ i ∈ Finset.range n, (1 + C ((i : ℝ) + 1) * X)
  have hQsucc (n : ℕ) : Q (n + 1) = Q n * (1 + C ((n : ℝ) + 1) * X) :=
    Finset.prod_range_succ _ _
  have hdeg (n : ℕ) : (Q n).natDegree = n := by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      have hfac : (1 + C ((n : ℝ) + 1) * X).natDegree = 1 := by
        rw [add_comm, ← C_1, natDegree_add_C, natDegree_C_mul (by positivity), natDegree_X]
      rw [hQsucc, natDegree_mul (by aesop) (by
        intro h
        rw [h, natDegree_zero] at hfac
        omega), ih, hfac]
  have hzero (n : ℕ) : (Q n).coeff 0 = 1 := by
    induction n with
    | zero => simp [Q]
    | succ n ih =>
      rw [hQsucc, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_zero, add_zero, ih]
  have hcoeff (n k : ℕ) (hk : k ≤ n) : 0 < (Q n).coeff k := by
    induction n generalizing k with
    | zero =>
      have : k = 0 := by omega
      simp [this, hzero]
    | succ n ih =>
      cases k with
      | zero => simp [hzero]
      | succ k =>
        have hprev : 0 < (Q n).coeff k := ih k (by omega)
        have hcur : 0 ≤ (Q n).coeff (k + 1) := by
          by_cases h : k + 1 ≤ n
          · exact (ih _ h).le
          · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega : (Q n).natDegree < k + 1)]
        rw [hQsucc, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X, coeff_mul_C]
        positivity
  let P (n : ℕ) := (Q n).comp (C (-(L n)⁻¹) * X)
  let a (n k : ℕ) := (Q n).coeff k * ((L n)⁻¹) ^ k
  let g (n k : ℕ) := if k = 0 then 0 else (a n k - a (n - 1) k) / a (n - 1) (k - 1)
  refine ⟨P, a, g, fun _ => 1, ?_, ?_, ?_, ?_⟩
  · intro n
    have hscale : (C (-(L n)⁻¹) * X).natDegree = 1 := by
      rw [natDegree_C_mul (by simp [(hL n).ne']), natDegree_X]
    exact ⟨by
      dsimp only [P]
      rw [natDegree_comp, hscale, hdeg, mul_one], by simp [a, hzero]⟩
  · intro n k
    simp only [P, comp_C_mul_X_coeff, a]
    rw [show -(L n)⁻¹ = (-1 : ℝ) * (L n)⁻¹ by ring, mul_pow]
    ring
  · intro n k
    simp only [g, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, one_mul]
    by_cases hk : k ≤ n
    · have hne : a n k ≠ 0 := by
        exact (mul_pos (hcoeff n k hk) (pow_pos (inv_pos.mpr (hL n)) k)).ne'
      field_simp
      ring
    · have ht : (Q (n + 1)).coeff (k + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
      have hn : (Q n).coeff (k + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega)
      simp [a, ht, hn]
  · intro n
    let r (i : Fin (n + 1)) := L (n + 1) / ((i.val : ℝ) + 1)
    refine ⟨r, ?_, fun i => div_pos (hL _) (by positivity), ?_, by simp [r], ?_⟩
    · intro i j hij
      have hd (k : Fin (n + 1)) : (k.val : ℝ) + 1 ≠ 0 := by positivity
      have he := (div_eq_div_iff (hd i) (hd j)).mp hij
      have hc : (i.val : ℝ) = j.val := by
        apply add_right_cancel (b := (1 : ℝ))
        exact (mul_left_cancel₀ (hL (n + 1)).ne' (by simpa [mul_comm] using he)).symm
      exact Fin.ext (by exact_mod_cast hc)
    · intro z
      dsimp only [P]
      rw [Polynomial.IsRoot, eval_map, eval₂_comp]
      dsimp only [Q]
      rw [eval₂_finsetProd, Finset.prod_eq_zero_iff]
      simp only [eval₂_add, eval₂_one, eval₂_mul, eval₂_C, eval₂_X, Complex.ofRealHom_eq_coe, Finset.mem_range]
      have hL' : (↑(L (n + 1)) : ℂ) ≠ 0 := by exact_mod_cast (hL (n + 1)).ne'
      constructor
      · rintro ⟨i, hi, hz⟩
        refine ⟨⟨i, hi⟩, ?_⟩
        have hpos : 0 < (i : ℝ) + 1 := by positivity
        have hc : (↑((i : ℝ) + 1) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        change z = (↑(L (n + 1) / ((i : ℝ) + 1)) : ℂ)
        push_cast at hc hz ⊢
        field_simp [hL', hc] at hz ⊢
        linear_combination -hz
      · rintro ⟨i, rfl⟩
        refine ⟨i, i.isLt, ?_⟩
        have hpos : 0 < (i.val : ℝ) + 1 := by positivity
        have hc : (↑((i.val : ℝ) + 1) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        dsimp [r]
        push_cast at hc ⊢
        field_simp [hL', hc]
        ring
    · intro i
      simp only [r, Fin.val_zero, Nat.cast_zero, zero_add, div_one]
      apply div_le_self (hL _).le
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
