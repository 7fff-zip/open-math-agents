import OMAStatements.S_oeis_a277346
import Mathlib

namespace GaussSq

open Finset MeasureTheory Filter
open scoped Topology Real

/-! ### the q-binomial theorem on the unit circle -/

open OMA.S_oeis_a277346 in
lemma gz (n k : ℕ) (h : n < k) : gaussian n k = 0 := by
  induction n generalizing k with
  | zero => rcases k with _ | k
            · omega
            · rfl
  | succ n ih =>
    rcases k with _ | k
    · omega
    · simp only [gaussian]
      rw [ih (k+1) (by omega), ih k (by omega)]; simp

/-- evaluation at a complex number -/
noncomputable def ev (p : Polynomial ℕ) (x : ℂ) : ℂ := p.eval₂ (Nat.castRingHom ℂ) x

open OMA.S_oeis_a277346 in
lemma qbin (n : ℕ) (z x : ℂ) : ∏ j ∈ range n, (1 + z * x ^ j) =
    ∑ k ∈ range (n+1), z ^ k * x ^ (k.choose 2) * ev (gaussian n k) x := by
  have h0 : ∀ m, ev (gaussian m 0) x = 1 := by intro m; rcases m with _ | m <;> simp [gaussian, ev]
  induction n with
  | zero => simp [gaussian, ev]
  | succ n ih =>
    rw [prod_range_succ, ih]
    have hr : ∀ k, ev (gaussian (n+1) (k+1)) x * x ^ ((k+1).choose 2) =
        ev (gaussian n (k+1)) x * x ^ ((k+1).choose 2) + x ^ n * (x ^ (k.choose 2) * ev (gaussian n k) x) := by
      intro k
      rcases Nat.lt_or_ge n k with h | h
      · rw [gz n k h, gz n (k+1) (by omega), gz (n+1) (k+1) (by omega)]; simp [ev]
      · simp only [gaussian]
        unfold ev
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X,
          Nat.choose_succ_succ k 1, Nat.choose_one_right, pow_add]
        have : x ^ n = x ^ (n-k) * x ^ k := by rw [← pow_add]; congr 1; omega
        rw [this]; ring
    rw [sum_range_succ' _ (n+1)]
    have e1 : ∀ k ∈ range (n+1), z ^ (k+1) * x ^ ((k+1).choose 2) * ev (gaussian (n+1) (k+1)) x =
        z ^ (k+1) * x ^ ((k+1).choose 2) * ev (gaussian n (k+1)) x +
        z * x ^ n * (z ^ k * x ^ (k.choose 2) * ev (gaussian n k) x) := by
      intro k _
      have := hr k
      linear_combination z ^ (k+1) * this
    rw [sum_congr rfl e1, sum_add_distrib, ← mul_sum, h0]
    have e2 : ∑ k ∈ range (n+1), z ^ k * x ^ (k.choose 2) * ev (gaussian n k) x =
        ∑ k ∈ range (n+1), z ^ (k+1) * x ^ ((k+1).choose 2) * ev (gaussian n (k+1)) x + 1 := by
      have h1 := sum_range_succ' (fun k => z ^ k * x ^ (k.choose 2) * ev (gaussian n k) x) (n+1)
      have h2 := sum_range_succ (fun k => z ^ k * x ^ (k.choose 2) * ev (gaussian n k) x) (n+1)
      have h3 : ev (gaussian n (n+1)) x = 0 := by rw [gz n (n+1) (by omega)]; simp [ev]
      rw [h3, mul_zero, add_zero] at h2
      rw [← h2, h1, h0]; simp
    have c0 : Nat.choose 0 2 = 0 := rfl
    rw [c0, pow_zero, pow_zero]
    linear_combination e2

lemma int_exp (m : ℤ) : ∫ θ in (-π)..π, Complex.exp (Complex.I * m * θ) = if m = 0 then 2 * (π : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (Complex.I * m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * (π : ℝ)) = Complex.exp (Complex.I * m * ((-π : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [this, sub_self, zero_div]

noncomputable def X (θ : ℝ) : ℂ := Complex.exp (Complex.I * θ)

lemma X_cont : Continuous X := by unfold X; fun_prop

lemma X_pow (θ : ℝ) (m : ℕ) : X θ ^ m = Complex.exp (Complex.I * ((m:ℤ):ℂ) * θ) := by
  unfold X; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma ev_cont (p : Polynomial ℕ) : Continuous fun θ : ℝ => ev p (X θ) := by
  unfold ev
  have : Continuous fun x : ℂ => p.eval₂ (Nat.castRingHom ℂ) x := by
    simp only [Polynomial.eval₂_eq_sum_range]; fun_prop
  exact this.comp X_cont

/-- coefficients by integration -/
lemma coeff_int (p : Polynomial ℕ) (m : ℕ) :
    ∫ θ in (-π)..π, ev p (X θ) * Complex.exp (-(Complex.I * (m:ℤ) * θ)) = 2 * π * (p.coeff m : ℂ) := by
  unfold ev
  simp only [Polynomial.eval₂_eq_sum_range, sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have : ∀ j ∈ range (p.natDegree + 1), ∫ θ in (-π)..π, (Nat.castRingHom ℂ) (p.coeff j) * X θ ^ j *
        Complex.exp (-(Complex.I * (m:ℤ) * θ)) = if j = m then 2 * (π:ℂ) * (p.coeff m : ℂ) else 0 := by
      intro j _
      have e : ∀ θ : ℝ, (Nat.castRingHom ℂ) (p.coeff j) * X θ ^ j * Complex.exp (-(Complex.I * (m:ℤ) * θ)) =
          (p.coeff j : ℂ) * Complex.exp (Complex.I * (((j:ℤ) - (m:ℤ) : ℤ) : ℂ) * θ) := by
        intro θ
        rw [X_pow, mul_assoc, ← Complex.exp_add]; simp only [eq_natCast]; congr 2; push_cast; ring
      simp only [e]
      rw [intervalIntegral.integral_const_mul, int_exp]
      by_cases h : j = m
      · subst h; simp; ring
      · rw [if_neg (by omega), if_neg h, mul_zero]
    rw [sum_congr rfl this, sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa using h)]; simp
  · intro j _
    refine Continuous.intervalIntegrable ?_ _ _
    have := X_cont
    fun_prop

/-! ### the cosine product -/

noncomputable def cc (n j : ℕ) : ℝ := j - ((n:ℝ) - 1) / 2
noncomputable def hh (n : ℕ) (ψ θ : ℝ) : ℝ := ∏ j ∈ range n, Real.cos ((ψ + cc n j * θ) / 2)

lemma hh_cont (n : ℕ) : Continuous fun z : ℝ × ℝ => hh n z.1 z.2 := by
  unfold hh; exact continuous_finsetProd _ fun j _ => by fun_prop

lemma one_add_exp (y : ℝ) : 1 + Complex.exp (Complex.I * y) =
    2 * Complex.exp (Complex.I * (y/2 : ℝ)) * (Real.cos (y/2) : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos]
  have e1 : Complex.exp (((y/2 : ℝ) : ℂ) * Complex.I) = Complex.exp (Complex.I * (y/2 : ℝ)) := by rw [mul_comm]
  have e2 : Complex.exp (-((y/2 : ℝ) : ℂ) * Complex.I) = (Complex.exp (Complex.I * (y/2 : ℝ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have e3 : Complex.exp (Complex.I * y) = Complex.exp (Complex.I * (y/2 : ℝ)) * Complex.exp (Complex.I * (y/2 : ℝ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2, e3]
  have := Complex.exp_ne_zero (Complex.I * (y/2 : ℝ))
  field_simp
  ring

lemma sum_cc (n : ℕ) : ∑ j ∈ range n, cc n j = 0 := by
  have h : ∀ n : ℕ, ∑ j ∈ range n, (j:ℝ) = n * (n-1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  unfold cc
  rw [sum_sub_distrib, h, sum_const, card_range, nsmul_eq_mul]; ring

lemma prod_eq (n : ℕ) (ψ θ : ℝ) : ∏ j ∈ range n, (1 + X (ψ - ((n:ℝ) - 1) / 2 * θ) * X θ ^ j) =
    2 ^ n * Complex.exp (Complex.I * ((n:ℝ) / 2 * ψ : ℝ)) * (hh n ψ θ : ℂ) := by
  have e : ∀ j ∈ range n, 1 + X (ψ - ((n:ℝ) - 1) / 2 * θ) * X θ ^ j =
      2 * Complex.exp (Complex.I * ((ψ + cc n j * θ) / 2 : ℝ)) * (Real.cos ((ψ + cc n j * θ) / 2) : ℂ) := by
    intro j _
    rw [← one_add_exp, X_pow]
    unfold X cc
    rw [← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [prod_congr rfl e, prod_mul_distrib, prod_mul_distrib, prod_const, card_range, ← Complex.exp_sum]
  have h2 : ∑ j ∈ range n, ((cc n j : ℝ) : ℂ) = 0 := by exact_mod_cast sum_cc n
  have h3 : ∑ j ∈ range n, Complex.I * (((ψ + cc n j * θ) / 2 : ℝ) : ℂ) = Complex.I * ((n:ℝ) / 2 * ψ : ℝ) := by
    push_cast
    rw [← mul_sum, ← sum_div, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, h2]; ring
  rw [h3]
  unfold hh
  push_cast
  rfl

/-- inner integral -/
noncomputable def J (n k : ℕ) (θ : ℝ) : ℂ :=
  ∫ ψ in (-π)..π, Complex.exp (Complex.I * (((n:ℝ) / 2 - k) * ψ : ℝ)) * (hh n ψ θ : ℂ)

open OMA.S_oeis_a277346 in
lemma gauss_int (n k : ℕ) (hk : k ≤ n) (θ : ℝ) :
    2 * π * (X θ ^ (k.choose 2) * ev (gaussian n k) (X θ)) =
      2 ^ n * Complex.exp (Complex.I * (k * (((n:ℝ) - 1) / 2) * θ : ℝ)) * J n k θ := by
  set f : ℝ → ℂ := fun φ => (∏ j ∈ range n, (1 + X φ * X θ ^ j)) * Complex.exp (-(Complex.I * (k:ℤ) * φ)) with hf
  have hper : Function.Periodic f (2 * π) := by
    intro φ
    simp only [hf]
    have e1 : X (φ + 2 * π) = X φ := by
      unfold X
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨1, by push_cast; ring⟩
    have e2 : Complex.exp (-(Complex.I * (k:ℤ) * ((φ + 2 * π : ℝ) : ℂ))) = Complex.exp (-(Complex.I * (k:ℤ) * φ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]; exact ⟨-k, by push_cast; ring⟩
    rw [e1, e2]
  have h1 : ∫ φ in (-π)..π, f φ = 2 * π * (X θ ^ (k.choose 2) * ev (gaussian n k) (X θ)) := by
    simp only [hf, qbin, sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · have : ∀ l ∈ range (n+1), ∫ φ in (-π)..π, X φ ^ l * X θ ^ (l.choose 2) * ev (gaussian n l) (X θ) *
          Complex.exp (-(Complex.I * (k:ℤ) * φ)) =
          if l = k then 2 * (π:ℂ) * (X θ ^ (k.choose 2) * ev (gaussian n k) (X θ)) else 0 := by
        intro l _
        have e : ∀ φ : ℝ, X φ ^ l * X θ ^ (l.choose 2) * ev (gaussian n l) (X θ) * Complex.exp (-(Complex.I * (k:ℤ) * φ)) =
            (X θ ^ (l.choose 2) * ev (gaussian n l) (X θ)) * Complex.exp (Complex.I * (((l:ℤ) - (k:ℤ) : ℤ) : ℂ) * φ) := by
          intro φ
          have : Complex.exp (Complex.I * (((l:ℤ) - (k:ℤ) : ℤ) : ℂ) * φ) = X φ ^ l * Complex.exp (-(Complex.I * (k:ℤ) * φ)) := by
            rw [X_pow, ← Complex.exp_add]; congr 1; push_cast; ring
          rw [this]; ring
        simp only [e]
        rw [intervalIntegral.integral_const_mul, int_exp]
        by_cases h : l = k
        · subst h; simp; ring
        · rw [if_neg (by omega), if_neg h, mul_zero]
      rw [sum_congr rfl this, sum_ite_eq', if_pos (mem_range.2 (by omega))]
    · intro l _
      refine Continuous.intervalIntegrable ?_ _ _
      have := X_cont
      fun_prop
  have h2 : ∫ φ in (-π)..π, f φ = ∫ ψ in (-π)..π, f (ψ - ((n:ℝ) - 1) / 2 * θ) := by
    rw [intervalIntegral.integral_comp_sub_right f]
    have := hper.intervalIntegral_add_eq (-π) (-π - ((n:ℝ) - 1) / 2 * θ)
    rw [show -π + 2 * π = π by ring, show -π - ((n:ℝ) - 1) / 2 * θ + 2 * π = π - ((n:ℝ) - 1) / 2 * θ by ring] at this
    exact this
  rw [← h1, h2]
  unfold J
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ψ _ => ?_
  simp only [hf]
  rw [prod_eq]
  have : Complex.exp (Complex.I * ((n:ℝ) / 2 * ψ : ℝ)) * Complex.exp (-(Complex.I * (k:ℤ) * ((ψ - ((n:ℝ) - 1) / 2 * θ : ℝ) : ℂ))) =
      Complex.exp (Complex.I * (k * (((n:ℝ) - 1) / 2) * θ : ℝ)) * Complex.exp (Complex.I * (((n:ℝ) / 2 - k) * ψ : ℝ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  linear_combination (2 ^ n * (hh n ψ θ : ℂ)) * this

noncomputable def B (n : ℕ) (θ : ℝ) : ℝ := ∫ ψ in (-π)..π, |hh n ψ θ|

lemma norm_I (y : ℝ) : ‖Complex.exp (Complex.I * (y:ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma J_le (n k : ℕ) (θ : ℝ) : ‖J n k θ‖ ≤ B n θ := by
  unfold J B
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun ψ _ => ?_
  beta_reduce
  rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-! ### decay -/

lemma both (a b : ℝ) (ha : 9/10 < Real.cos a) (hb : 9/10 < Real.cos b) : 6/10 < Real.cos (b - a) := by
  rw [Real.cos_sub]
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  nlinarith [sq_nonneg (Real.sin a + Real.sin b), mul_pos (sub_pos.2 ha) (sub_pos.2 hb)]

/-- a shift that rotates by a definite amount -/
lemma shift (n : ℕ) (θ : ℝ) (hn : 0 < n) (h0 : 3 / (2 * n) ≤ θ) (hpi : θ ≤ π) :
    ∃ h : ℕ, 3 * h ≤ 2 * n + 3 ∧ Real.cos (h * θ) ≤ 6/10 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hθ : 0 < θ := lt_of_lt_of_le (by positivity) h0
  have hc1 := Real.cos_one_le
  by_cases h1 : 1 ≤ θ
  · refine ⟨1, by omega, ?_⟩
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hpi h1
    rw [Nat.cast_one, one_mul]; linarith
  · have h1' := not_le.1 h1
    refine ⟨⌈1/θ⌉₊, ?_, ?_⟩
    · have h2 := Nat.ceil_lt_add_one (show 0 ≤ 1/θ by positivity)
      have h3 : 1/θ ≤ 2 * n / 3 := by
        rw [div_le_iff₀ hθ]
        rw [div_le_iff₀ (by positivity)] at h0
        linarith
      have h4 : (3:ℝ) * (⌈1/θ⌉₊ : ℕ) < ((2 * n + 3 : ℕ) : ℝ) := by push_cast; linarith
      have : 3 * ⌈1/θ⌉₊ < 2 * n + 3 := by exact_mod_cast h4
      omega
    · have h2 := Nat.ceil_lt_add_one (show 0 ≤ 1/θ by positivity)
      have h3 := Nat.le_ceil (1/θ)
      have e1 : 1 ≤ (⌈1/θ⌉₊ : ℝ) * θ := by rw [div_le_iff₀ hθ] at h3; exact h3
      have e2 : (⌈1/θ⌉₊ : ℝ) * θ ≤ π := by
        have : (⌈1/θ⌉₊ : ℝ) * θ ≤ (1/θ + 1) * θ := mul_le_mul_of_nonneg_right h2.le hθ.le
        have e : (1/θ + 1) * θ = 1 + θ := by field_simp
        linarith [Real.pi_gt_three]
      have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) e2 e1
      linarith

/-- at least a sixth of the indices avoid a set with no two elements at distance `h` -/
lemma sparse (n h : ℕ) (B : Finset ℕ) (hB : B ⊆ range n) (hh : 3 * h ≤ 2 * n + 3)
    (hs : ∀ j ∈ B, j + h < n → j + h ∉ B) : n ≤ 6 * (range n \ B).card + 3 := by
  have h1 : (B.filter (fun j => j + h < n)).card ≤ (range n \ B).card := by
    refine card_le_card_of_injOn (fun j => j + h) ?_ ?_
    · intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      exact mem_coe.2 (mem_sdiff.2 ⟨mem_range.2 hj2, hs j hj1 hj2⟩)
    · intro a _ b _ hab
      exact Nat.add_right_cancel hab
  have h2 : (range (n - h)).card ≤ (B.filter (fun j => j + h < n)).card + (range n \ B).card := by
    rw [← card_union_of_disjoint]
    · refine card_le_card fun j hj => ?_
      have hj' := mem_range.1 hj
      by_cases hb : j ∈ B
      · exact mem_union_left _ (mem_filter.2 ⟨hb, by omega⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨mem_range.2 (by omega), hb⟩)
    · rw [disjoint_left]
      intro j hj hj'
      exact (mem_sdiff.1 hj').2 (mem_filter.1 hj).1
  rw [card_range] at h2
  omega

lemma cq (x : ℝ) (hx : |x| ≤ π) : Real.cos x ≤ 1 - 2 / π ^ 2 * x ^ 2 := by
  have hp := Real.pi_pos
  have h1 : Real.cos x = 1 - 2 * Real.sin (|x| / 2) ^ 2 := by
    rw [← Real.cos_abs x]
    have := Real.cos_two_mul (|x| / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at this
    have h2 := Real.sin_sq_add_cos_sq (|x| / 2)
    linarith
  have h2 := Real.mul_le_sin (x := |x| / 2) (by positivity) (by linarith)
  have h3 : (2 / π * (|x| / 2)) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h4 : (2 / π * (|x| / 2)) ^ 2 = x ^ 2 / π ^ 2 := by rw [← sq_abs x]; field_simp
  rw [h1]
  have h5 : 2 / π ^ 2 * x ^ 2 = 2 * (x ^ 2 / π ^ 2) := by ring
  rw [h5]; linarith

lemma prod_diff (N : ℕ) (a b : ℕ → ℝ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1) :
    |∏ i ∈ range N, a i - ∏ i ∈ range N, b i| ≤ ∑ i ∈ range N, |a i - b i| := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hpb : |∏ i ∈ range N, b i| ≤ 1 := by
      rw [abs_prod]; exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hb i)
    calc _ = |(∏ i ∈ range N, a i - ∏ i ∈ range N, b i) * a N + (∏ i ∈ range N, b i) * (a N - b N)| := by
          congr 1; ring
      _ ≤ |∏ i ∈ range N, a i - ∏ i ∈ range N, b i| * |a N| + |∏ i ∈ range N, b i| * |a N - b N| := by
          refine (abs_add_le _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
      _ ≤ _ := add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (ha N)).trans ih)
          (mul_le_of_le_one_left (abs_nonneg _) hpb)


lemma prod_bound (n : ℕ) (a : ℕ → ℝ) (ha : ∀ j, |a j| ≤ 1) (C : Finset ℕ) (hC : C ⊆ range n)
    (hb : ∀ j ∈ C, |a j| ≤ 98/100) (hn : n ≤ 6 * C.card + 3) : |∏ j ∈ range n, a j| ≤ (997/1000) ^ (n - 3) := by
  rw [abs_prod, ← prod_sdiff hC]
  have h1 : ∏ j ∈ range n \ C, |a j| ≤ 1 := prod_le_one (fun _ _ => abs_nonneg _) fun j _ => ha j
  have h2 : ∏ j ∈ C, |a j| ≤ (98/100) ^ C.card := by
    rw [← prod_const]; exact prod_le_prod (fun _ _ => abs_nonneg _) hb
  calc _ ≤ 1 * (98/100 : ℝ) ^ C.card := mul_le_mul h1 h2 (prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
    _ ≤ ((997/1000 : ℝ) ^ 6) ^ C.card := by
        rw [one_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (997/1000 : ℝ) ^ (6 * C.card) := by rw [← pow_mul]
    _ ≤ _ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma half_cos (x : ℝ) (h : Real.cos x ≤ 9/10) : |Real.cos (x/2)| ≤ 98/100 := by
  have h1 := Real.cos_sq (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h1
  rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs, h1]
  linarith

lemma far1 (n : ℕ) (ψ θ : ℝ) (hn : 0 < n) (h0 : 3 / (2 * n) ≤ θ) (hpi : θ ≤ π) :
    |hh n ψ θ| ≤ (997/1000) ^ (n - 3) := by
  obtain ⟨h, hh', hcos⟩ := shift n θ hn h0 hpi
  set B' := (range n).filter (fun j => 9/10 < Real.cos (ψ + cc n j * θ)) with hB
  unfold hh
  refine prod_bound n _ (fun j => Real.abs_cos_le_one _) (range n \ B') sdiff_subset ?_
    (sparse n h B' (filter_subset _ _) hh' ?_)
  · intro j hj
    obtain ⟨hj1, hj2⟩ := mem_sdiff.1 hj
    refine half_cos _ ?_
    by_contra hc
    exact hj2 (mem_filter.2 ⟨hj1, not_le.1 hc⟩)
  · intro j hj hjn hj'
    have a1 := (mem_filter.1 hj).2
    have a2 := (mem_filter.1 hj').2
    have := both _ _ a1 a2
    rw [show ψ + cc n (j+h) * θ - (ψ + cc n j * θ) = h * θ by unfold cc; push_cast; ring] at this
    linarith

lemma cc_abs (n j : ℕ) (hj : j < n) : |cc n j| ≤ n / 2 := by
  have h1 : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
  have h2 : (0:ℝ) ≤ j := by positivity
  unfold cc
  rw [abs_le]; constructor <;> linarith

lemma small (n j : ℕ) (θ : ℝ) (hn : 0 < n) (hj : j < n) (hθ : |θ| ≤ 3 / (2 * n)) : |cc n j * θ| ≤ 3/4 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_mul]
  calc |cc n j| * |θ| ≤ (n/2) * (3 / (2 * n)) := mul_le_mul (cc_abs n j hj) hθ (abs_nonneg _) (by positivity)
    _ = 3/4 := by field_simp; norm_num

lemma far2 (n : ℕ) (ψ θ : ℝ) (hn : 0 < n) (hθ : |θ| ≤ 3 / (2 * n)) (h1 : 2 ≤ |ψ|) (hpi : |ψ| ≤ π) :
    |hh n ψ θ| ≤ (997/1000) ^ (n - 3) := by
  unfold hh
  refine prod_bound n _ (fun j => Real.abs_cos_le_one _) (range n) subset_rfl ?_ (by rw [card_range]; omega)
  intro j hj
  have hs := small n j θ hn (mem_range.1 hj) hθ
  refine half_cos _ ?_
  set x := ψ + cc n j * θ with hx
  have hp := Real.pi_gt_three
  have l1 : 1 ≤ |x| := by
    have := abs_sub_abs_le_abs_sub ψ (-(cc n j * θ))
    rw [sub_neg_eq_add, abs_neg] at this
    linarith
  have l2 : |x| ≤ π + 3/4 := (abs_add_le _ _).trans (by linarith)
  rw [← Real.cos_abs]
  by_cases hc : |x| ≤ π
  · have := Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) hc l1
    have := Real.cos_one_le
    linarith
  · have hc' := not_le.1 hc
    have : Real.cos |x| ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith

lemma hh_even (n : ℕ) (ψ θ : ℝ) : |hh n ψ (-θ)| = |hh n ψ θ| := by
  congr 1
  unfold hh
  rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  congr 2
  have : cc n (n - 1 - j) = -cc n j := by
    unfold cc
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]; ring

lemma far (n : ℕ) (ψ θ : ℝ) (hn : 0 < n) (hψ : |ψ| ≤ π) (hθ : |θ| ≤ π) (h : 2 ≤ |ψ| ∨ 3 / (2 * n) ≤ |θ|) :
    |hh n ψ θ| ≤ (997/1000) ^ (n - 3) := by
  by_cases hc : 3 / (2 * (n:ℝ)) ≤ |θ|
  · rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at hc hθ; exact far1 n ψ θ hn hc hθ
    · rw [abs_of_nonpos h0] at hc hθ
      rw [← hh_even]; exact far1 n ψ (-θ) hn hc hθ
  · exact far2 n ψ θ hn (not_le.1 hc).le (h.resolve_right hc) hψ

lemma sum_cc2 (n : ℕ) : ∑ j ∈ range n, cc n j ^ 2 = n * ((n:ℝ) ^ 2 - 1) / 12 := by
  have h1 : ∀ m : ℕ, ∑ j ∈ range m, (j:ℝ) = m * (m-1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ m : ℕ, ∑ j ∈ range m, (j:ℝ) ^ 2 = m * (m-1) * (2*m-1) / 6 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have e : ∀ j ∈ range n, cc n j ^ 2 = (j:ℝ)^2 - ((n:ℝ) - 1) * j + (((n:ℝ) - 1)/2)^2 := by
    intro j _; unfold cc; ring
  rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, sum_const, card_range, nsmul_eq_mul]
  ring

lemma sum_x2 (n : ℕ) (ψ θ : ℝ) : ∑ j ∈ range n, (ψ + cc n j * θ) ^ 2 = n * ψ ^ 2 + n * ((n:ℝ) ^ 2 - 1) / 12 * θ ^ 2 := by
  have e : ∀ j ∈ range n, (ψ + cc n j * θ) ^ 2 = ψ ^ 2 + 2 * ψ * θ * cc n j + θ ^ 2 * cc n j ^ 2 := fun j _ => by ring
  rw [sum_congr rfl e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_cc, sum_cc2, sum_const, card_range,
    nsmul_eq_mul]; ring

lemma near (n : ℕ) (ψ θ : ℝ) (hn : 2 ≤ n) (hψ : |ψ| ≤ 2) (hθ : |θ| ≤ 3 / (2 * n)) :
    |hh n ψ θ| ≤ Real.exp (-((n * ψ ^ 2 + n ^ 3 / 16 * θ ^ 2) / (2 * π ^ 2))) := by
  have hp := Real.pi_pos
  have hp3 := Real.pi_gt_three
  have hb : ∀ j ∈ range n, |Real.cos ((ψ + cc n j * θ) / 2)| ≤ Real.exp (-((ψ + cc n j * θ) ^ 2 / (2 * π ^ 2))) := by
    intro j hj
    have hs := small n j θ (by omega) (mem_range.1 hj) hθ
    set x := ψ + cc n j * θ with hx
    have l2 : |x| ≤ 11/4 := (abs_add_le _ _).trans (by linarith)
    have l3 : |x/2| ≤ 11/8 := by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]; linarith
    have c1 := cq (x/2) (by linarith)
    have p1 : 0 ≤ Real.cos (x/2) := by
      have := abs_le.1 l3
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [abs_of_nonneg p1]
    have e := Real.add_one_le_exp (-(x ^ 2 / (2 * π ^ 2)))
    have : 2 / π ^ 2 * (x/2) ^ 2 = x ^ 2 / (2 * π ^ 2) := by field_simp
    linarith
  unfold hh
  rw [abs_prod]
  refine (prod_le_prod (fun _ _ => abs_nonneg _) hb).trans ?_
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [sum_neg_distrib, ← sum_div, sum_x2, neg_le_neg_iff]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have : (n:ℝ) ^ 3 / 16 * θ ^ 2 ≤ n * ((n:ℝ) ^ 2 - 1) / 12 * θ ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith

/-! ### scaling -/

noncomputable def s1 (n : ℕ) : ℝ := Real.sqrt n
noncomputable def s2 (n : ℕ) : ℝ := n * Real.sqrt n

lemma clt (u v : ℝ) : Tendsto (fun n : ℕ => hh n (u / s1 n) (v / s2 n)) atTop (𝓝 (Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96)))) := by
  set M : ℝ := u ^ 2 + v ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  have hi : Tendsto (fun n : ℕ => 1 / (n:ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hgauss : Tendsto (fun n : ℕ => Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96 * (1 - 1 / (n:ℝ) * (1 / (n:ℝ)))))) atTop
      (𝓝 (Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96 * (1 - 0 * 0))))) :=
    (Real.continuous_exp.tendsto _).comp ((((hi.mul hi).const_sub 1).const_mul (v ^ 2 / 96)).const_add (u ^ 2 / 8)).neg
  rw [mul_zero, sub_zero, mul_one] at hgauss
  have herr : Tendsto (fun n : ℕ => M ^ 2 * (1 / (n:ℝ))) atTop (𝓝 0) := by
    have := hi.const_mul (M ^ 2); rwa [mul_zero] at this
  have hd : ∀ᶠ n : ℕ in atTop, |hh n (u / s1 n) (v / s2 n) -
      Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96 * (1 - 1 / (n:ℝ) * (1 / (n:ℝ)))))| ≤ M ^ 2 * (1 / (n:ℝ)) := by
    have hsm := (hi.const_mul M)
    rw [mul_zero] at hsm
    filter_upwards [hsm.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), eventually_gt_atTop 0] with n h1 hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    set φ := u / s1 n with hφ
    set θ := v / s2 n with hθ
    have e1 : φ ^ 2 = u ^ 2 / n := by rw [hφ, div_pow]; unfold s1; rw [Real.sq_sqrt hn0.le]
    have e2 : θ ^ 2 = v ^ 2 / n ^ 3 := by
      rw [hθ, div_pow]; unfold s2; rw [mul_pow, Real.sq_sqrt hn0.le]; congr 1
    have eb : Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96 * (1 - 1 / (n:ℝ) * (1 / (n:ℝ))))) =
        ∏ j ∈ range n, Real.exp (-((φ + cc n j * θ) ^ 2 / 8)) := by
      rw [← Real.exp_sum, sum_neg_distrib, ← sum_div, sum_x2, e1, e2]
      congr 2
      field_simp
      ring
    rw [eb]
    unfold hh
    refine (prod_diff n _ _ (fun j => Real.abs_cos_le_one _) (fun j => ?_)).trans ?_
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ (φ + cc n j * θ) ^ 2 / 8 := by positivity
      linarith
    · have hterm : ∀ j ∈ range n, |Real.cos ((φ + cc n j * θ) / 2) - Real.exp (-((φ + cc n j * θ) ^ 2 / 8))| ≤ (M / n) ^ 2 := by
        intro j hj
        have hcj := cc_abs n j (mem_range.1 hj)
        set y := (φ + cc n j * θ) / 2 with hy
        have hc2 : cc n j ^ 2 ≤ (n/2 : ℝ) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcj 2
        have hct : (cc n j * θ) ^ 2 ≤ v ^ 2 / n := by
          rw [mul_pow, e2]
          calc cc n j ^ 2 * (v ^ 2 / n ^ 3) ≤ (n/2 : ℝ) ^ 2 * (v ^ 2 / n ^ 3) :=
                mul_le_mul_of_nonneg_right hc2 (by positivity)
            _ = (v ^ 2 / n) / 4 := by field_simp; ring
            _ ≤ v ^ 2 / n := by have : 0 ≤ v ^ 2 / n := by positivity
                                linarith
        have hy2 : y ^ 2 ≤ M / n := by
          have : y ^ 2 ≤ (φ ^ 2 + (cc n j * θ) ^ 2) / 2 := by rw [hy]; nlinarith [sq_nonneg (φ - cc n j * θ)]
          have h3 : M / n = u ^ 2 / n + v ^ 2 / n := by rw [hM, add_div]
          have : 0 ≤ M / n := by positivity
          linarith
        have hMn : M / n ≤ 1 := by rw [mul_one_div] at h1; exact h1.le
        have b1 : |y| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; linarith
        have c1' : |Real.cos y - (1 - y ^ 2 / 2)| ≤ (y ^ 2) ^ 2 * (5 / 96) := by
          refine (Real.cos_bound b1).trans (le_of_eq ?_)
          rw [← pow_mul, ← abs_pow, abs_of_nonneg (by positivity)]
        have p1 : 0 ≤ y ^ 2 := sq_nonneg _
        have ez : (φ + cc n j * θ) ^ 2 / 8 = y ^ 2 / 2 := by rw [hy]; ring
        rw [ez]
        have hexp : |Real.exp (-(y ^ 2 / 2)) - (1 - y ^ 2 / 2)| ≤ (y ^ 2 / 2) ^ 2 := by
          have := Real.abs_exp_sub_one_sub_id_le (x := -(y ^ 2 / 2)) (by
            rw [abs_neg, abs_of_nonneg (by positivity)]; linarith)
          rw [show Real.exp (-(y ^ 2 / 2)) - 1 - -(y ^ 2 / 2) = Real.exp (-(y ^ 2 / 2)) - (1 - y ^ 2 / 2) by ring] at this
          simpa using this
        have h1' := abs_le.1 c1'
        have h3' := abs_le.1 hexp
        have hS : (y ^ 2) ^ 2 ≤ (M / n) ^ 2 := pow_le_pow_left₀ p1 hy2 2
        have hzz : (y ^ 2 / 2) ^ 2 = (y ^ 2) ^ 2 / 4 := by ring
        have : 0 ≤ (y ^ 2) ^ 2 := by positivity
        rw [abs_le]
        constructor <;> linarith [h1'.1, h1'.2, h3'.1, h3'.2]
      refine (sum_le_sum hterm).trans (le_of_eq ?_)
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg0 := (tendsto_iff_norm_sub_tendsto_zero.1 hgauss)
  have htot := herr.add hg0
  rw [add_zero] at htot
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ htot
  filter_upwards [hd] with n h
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96 * (1 - 1 / (n:ℝ) * (1 / (n:ℝ)))))) _).trans
    (add_le_add ?_ le_rfl)
  rw [Real.norm_eq_abs]; exact h


/-! ### inner integrals -/

/-- an admissible family: modulus `|hh|`, Gaussian limit -/
structure Fam (F : ℕ → ℝ → ℝ → ℂ) : Prop where
  cont : ∀ n, Continuous fun z : ℝ × ℝ => F n z.1 z.2
  norm : ∀ n ψ θ, ‖F n ψ θ‖ = |hh n ψ θ|
  lim : ∀ u v : ℝ, Tendsto (fun n : ℕ => F n (u / s1 n) (v / s2 n)) atTop (𝓝 ((Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96)) : ℝ) : ℂ))

noncomputable def In (F : ℕ → ℝ → ℝ → ℂ) (n : ℕ) (θ : ℝ) : ℂ := ∫ ψ in (-π)..π, F n ψ θ

lemma s1_pos (n : ℕ) (hn : 0 < n) : 0 < s1 n := Real.sqrt_pos.2 (by exact_mod_cast hn)
lemma s2_pos (n : ℕ) (hn : 0 < n) : 0 < s2 n := mul_pos (by exact_mod_cast hn) (s1_pos n hn)
lemma s1_sq (n : ℕ) : s1 n ^ 2 = n := Real.sq_sqrt (by positivity)
lemma s1_top : Tendsto s1 atTop atTop := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

noncomputable def qq (n : ℕ) : ℝ := (997/1000) ^ (n - 3)

lemma qq_small (k : ℕ) : Tendsto (fun n : ℕ => (n:ℝ) ^ k * qq n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k (r := (997/1000 : ℝ)) (by
    rw [abs_of_pos (by norm_num)]; norm_num)).div_const ((997/1000) ^ 3)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have : (997/1000 : ℝ) ^ n = (997/1000) ^ (n-3) * (997/1000) ^ 3 := by rw [← pow_add]; congr 1; omega
  unfold qq
  rw [this]; field_simp

section
variable {F : ℕ → ℝ → ℝ → ℂ} (hF : Fam F)
include hF

lemma slice (n : ℕ) (θ : ℝ) : Continuous fun ψ => F n ψ θ := (hF.cont n).comp (by fun_prop : Continuous fun ψ : ℝ => (ψ, θ))

lemma In_cont (n : ℕ) : Continuous (In F n) := by
  unfold In
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  exact (hF.cont n).comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.2, z.1))

/-- splitting off the tail of the inner integral -/
lemma In_split (n : ℕ) (hn : 0 < n) (θ : ℝ) (hθ : |θ| ≤ π) :
    ‖In F n θ - ∫ ψ in (-2:ℝ)..2, F n ψ θ‖ ≤ 2 * π * qq n := by
  have hp := Real.pi_gt_three
  have hi : ∀ a b, IntervalIntegrable (fun ψ => F n ψ θ) volume a b := fun a b => (slice hF n θ).intervalIntegrable a b
  have e : In F n θ - ∫ ψ in (-2:ℝ)..2, F n ψ θ = (∫ ψ in (-π)..(-2), F n ψ θ) + ∫ ψ in (2:ℝ)..π, F n ψ θ := by
    unfold In
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-π) (-2)) (hi (-2) π),
      ← intervalIntegral.integral_add_adjacent_intervals (hi (-2) 2) (hi 2 π)]
    ring
  have b1 : ‖∫ ψ in (-π)..(-2), F n ψ θ‖ ≤ qq n * |-2 - -π| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ψ hψ => ?_
    rw [Set.uIoc_of_le (by linarith)] at hψ
    rw [hF.norm]
    have h1 : |ψ| ≤ π := abs_le.2 ⟨hψ.1.le, by linarith [hψ.2]⟩
    exact far n ψ θ hn h1 hθ (Or.inl (by rw [abs_of_nonpos (by linarith [hψ.2])]; linarith [hψ.2]))
  have b2 : ‖∫ ψ in (2:ℝ)..π, F n ψ θ‖ ≤ qq n * |π - 2| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun ψ hψ => ?_
    rw [Set.uIoc_of_le (by linarith)] at hψ
    rw [hF.norm]
    have h1 : |ψ| ≤ π := abs_le.2 ⟨by linarith [hψ.1], hψ.2⟩
    exact far n ψ θ hn h1 hθ (Or.inl (by rw [abs_of_nonneg (by linarith [hψ.1])]; exact hψ.1.le))
  have hq : 0 ≤ qq n := by unfold qq; positivity
  rw [abs_of_nonneg (by linarith)] at b1 b2
  rw [e]
  refine (norm_add_le _ _).trans ?_
  nlinarith

lemma In_far (n : ℕ) (hn : 0 < n) (θ : ℝ) (hθ : |θ| ≤ π) (h : 3 / (2 * (n:ℝ)) ≤ |θ|) : ‖In F n θ‖ ≤ 2 * π * qq n := by
  have hp := Real.pi_pos
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (f := fun ψ => F n ψ θ) (C := qq n)
    (fun ψ hψ => by
      rw [Set.uIoc_of_le (by linarith)] at hψ
      rw [hF.norm]
      exact far n ψ θ hn (abs_le.2 ⟨hψ.1.le, hψ.2⟩) hθ (Or.inr h))
  rw [abs_of_nonneg (by linarith)] at this
  unfold In
  linarith

/-- rescaled truncated integrand -/
noncomputable def H (F : ℕ → ℝ → ℝ → ℂ) (n : ℕ) (v u : ℝ) : ℂ :=
  Set.indicator (Set.Ioc (-(2 * s1 n)) (2 * s1 n)) (fun u => F n (u / s1 n) (v / s2 n)) u

omit hF in
lemma H_int (n : ℕ) (hn : 0 < n) (v : ℝ) : ∫ u, H F n v u = s1 n * ∫ ψ in (-2:ℝ)..2, F n ψ (v / s2 n) := by
  have hs := s1_pos n hn
  unfold H
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have := intervalIntegral.integral_comp_div (a := -(2 * s1 n)) (b := 2 * s1 n) (fun ψ => F n ψ (v / s2 n)) hs.ne'
  rw [neg_div, mul_div_cancel_right₀ _ hs.ne', Complex.real_smul] at this
  exact this

lemma H_bound (n : ℕ) (hn : 2 ≤ n) (v : ℝ) (hv : |v| ≤ 3/2 * s1 n) (u : ℝ) :
    ‖H F n v u‖ ≤ Real.exp (-(1 / (32 * π ^ 2)) * v ^ 2) * Real.exp (-(1 / (2 * π ^ 2)) * u ^ 2) := by
  have hn0 : (0:ℝ) < n := by positivity
  have hs := s1_pos n (by omega)
  have hs2 := s2_pos n (by omega)
  have hsq := s1_sq n
  unfold H
  by_cases hu : u ∈ Set.Ioc (-(2 * s1 n)) (2 * s1 n)
  · rw [Set.indicator_of_mem hu, hF.norm]
    have e1 : |u / s1 n| ≤ 2 := by
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]; exact abs_le.2 ⟨hu.1.le, hu.2⟩
    have e2 : |v / s2 n| ≤ 3 / (2 * n) := by
      rw [abs_div, abs_of_pos hs2, div_le_div_iff₀ hs2 (by positivity)]
      have : s2 n = n * s1 n := rfl
      rw [this]; nlinarith
    refine (near n _ _ hn e1 e2).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    have h2 : s2 n ^ 2 = n ^ 3 := by
      have : s2 n = n * s1 n := rfl
      rw [this, mul_pow, hsq]; ring
    rw [div_pow, div_pow, hsq, h2]
    have := Real.pi_pos
    field_simp
    ring
  · rw [Set.indicator_of_notMem hu, norm_zero]; positivity

omit hF in
noncomputable def C0 : ℝ := ∫ u : ℝ, Real.exp (-(1 / (2 * π ^ 2)) * u ^ 2)

lemma stage1_bound (n : ℕ) (hn : 2 ≤ n) (v : ℝ) (hv : |v| ≤ 3/2 * s1 n) :
    ‖∫ u, H F n v u‖ ≤ C0 * Real.exp (-(1 / (32 * π ^ 2)) * v ^ 2) := by
  have hp := Real.pi_pos
  have := norm_integral_le_of_norm_le (μ := volume) (f := H F n v)
    (g := fun u => Real.exp (-(1 / (32 * π ^ 2)) * v ^ 2) * Real.exp (-(1 / (2 * π ^ 2)) * u ^ 2))
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _) (Eventually.of_forall (H_bound hF n hn v hv))
  rw [integral_const_mul, mul_comm] at this
  exact this

lemma stage1_lim (v : ℝ) : Tendsto (fun n => ∫ u, H F n v u) atTop
    (𝓝 ((Real.sqrt (8 * π) * Real.exp (-(v ^ 2 / 96)) : ℝ) : ℂ)) := by
  have hp := Real.pi_pos
  have hlim : ∫ u : ℝ, Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96)) = Real.sqrt (8 * π) * Real.exp (-(v ^ 2 / 96)) := by
    have e : ∀ u : ℝ, Real.exp (-(u ^ 2 / 8 + v ^ 2 / 96)) = Real.exp (-(1/8) * u ^ 2) * Real.exp (-(v ^ 2 / 96)) := by
      intro u; rw [← Real.exp_add]; congr 1; ring
    simp only [e]
    rw [integral_mul_const, integral_gaussian]
    congr 2; ring
  rw [← hlim, ← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u => Real.exp (-(1 / (32 * π ^ 2)) * v ^ 2) * Real.exp (-(1 / (2 * π ^ 2)) * u ^ 2)) ?_ ?_
    ((integrable_exp_neg_mul_sq (by positivity)).const_mul _) ?_
  · refine Eventually.of_forall fun n => ?_
    unfold H
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    exact ((hF.cont n).comp (by fun_prop : Continuous fun u : ℝ => (u / s1 n, v / s2 n))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 2, s1_top.eventually_ge_atTop |v|] with n hn hv
    have := s1_pos n (by omega)
    exact Eventually.of_forall (H_bound hF n hn v (by linarith))
  · refine Eventually.of_forall fun u => ?_
    refine (hF.lim u v).congr' ?_
    filter_upwards [s1_top.eventually_gt_atTop |u|] with n hn
    unfold H
    have a1 := abs_lt.1 hn
    have : 0 ≤ s1 n := Real.sqrt_nonneg _
    rw [Set.indicator_of_mem]
    exact ⟨by linarith, by linarith⟩

/-- rescaled inner integral -/
noncomputable def Jn (F : ℕ → ℝ → ℝ → ℂ) (n : ℕ) (v : ℝ) : ℂ := s1 n * In F n (v / s2 n)

lemma arg_pi (n : ℕ) (hn : 0 < n) (v : ℝ) (hv : |v| ≤ 3/2 * s1 n) : |v / s2 n| ≤ π := by
  have hs := s1_pos n hn
  have hs2 := s2_pos n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_div, abs_of_pos hs2, div_le_iff₀ hs2]
  have : s2 n = n * s1 n := rfl
  rw [this]
  have := Real.pi_gt_three
  nlinarith [mul_pos hs (by linarith : (0:ℝ) < n)]

lemma Jn_diff (n : ℕ) (hn : 0 < n) (v : ℝ) (hv : |v| ≤ 3/2 * s1 n) :
    ‖Jn F n v - ∫ u, H F n v u‖ ≤ s1 n * (2 * π * qq n) := by
  have hs := s1_pos n hn
  rw [H_int n hn]
  unfold Jn
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
  exact mul_le_mul_of_nonneg_left (In_split hF n hn _ (arg_pi hF n hn v hv)) hs.le

omit hF in
lemma s1q : Tendsto (fun n => s1 n * (2 * π * qq n)) atTop (𝓝 0) := by
  have hp := Real.pi_pos
  have h := (qq_small 1).const_mul (2 * π)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h
  · have : 0 ≤ s1 n := Real.sqrt_nonneg _
    have : 0 ≤ qq n := by unfold qq; positivity
    positivity
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hq : 0 ≤ qq n := by unfold qq; positivity
    have h1 : s1 n ≤ n := by
      unfold s1; rw [Real.sqrt_le_left (by linarith)]; nlinarith
    rw [pow_one]
    calc s1 n * (2 * π * qq n) ≤ n * (2 * π * qq n) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring

lemma Jn_lim (v : ℝ) : Tendsto (fun n => Jn F n v) atTop (𝓝 ((Real.sqrt (8 * π) * Real.exp (-(v ^ 2 / 96)) : ℝ) : ℂ)) := by
  have hd : Tendsto (fun n => Jn F n v - ∫ u, H F n v u) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ s1q
    filter_upwards [eventually_gt_atTop 0, s1_top.eventually_ge_atTop |v|] with n hn hv
    have := s1_pos n hn
    exact Jn_diff hF n hn v (by linarith)
  have := hd.add (stage1_lim hF v)
  rw [zero_add] at this
  exact this.congr fun n => by ring

/-- the truncated square -/
noncomputable def Kn (F : ℕ → ℝ → ℝ → ℂ) (n : ℕ) (v : ℝ) : ℂ :=
  Set.indicator (Set.Ioc (-(3/2 * s1 n)) (3/2 * s1 n)) (fun v => Jn F n v ^ 2) v

lemma Kn_lim (v : ℝ) : Tendsto (fun n => Kn F n v) atTop (𝓝 ((8 * π * Real.exp (-(1/48) * v ^ 2) : ℝ) : ℂ)) := by
  have hp := Real.pi_pos
  have h := (Jn_lim hF v).pow 2
  have e : (((Real.sqrt (8 * π) * Real.exp (-(v ^ 2 / 96)) : ℝ) : ℂ)) ^ 2 = ((8 * π * Real.exp (-(1/48) * v ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 3; push_cast; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [s1_top.eventually_gt_atTop |v|] with n hn
  unfold Kn
  have a1 := abs_lt.1 hn
  have : 0 ≤ s1 n := Real.sqrt_nonneg _
  rw [Set.indicator_of_mem]
  exact ⟨by linarith, by linarith⟩

lemma Kn_bound : ∀ᶠ n : ℕ in atTop, ∀ v, ‖Kn F n v‖ ≤
    2 * C0 ^ 2 * Real.exp (-(1 / (16 * π ^ 2)) * v ^ 2) + 2 * (1 + v ^ 2)⁻¹ := by
  have hp := Real.pi_pos
  have hsm := ((qq_small 1).pow 2).const_mul (13 * π ^ 2)
  norm_num at hsm
  filter_upwards [hsm.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)), eventually_ge_atTop 2] with n h1 hn v
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hs := s1_pos n (by omega)
  have hsq := s1_sq n
  have hq : 0 ≤ qq n := by unfold qq; positivity
  unfold Kn
  by_cases hv : v ∈ Set.Ioc (-(3/2 * s1 n)) (3/2 * s1 n)
  · rw [Set.indicator_of_mem hv, norm_pow]
    have hv' : |v| ≤ 3/2 * s1 n := abs_le.2 ⟨hv.1.le, hv.2⟩
    have b1 := stage1_bound hF n hn v hv'
    have b2 := Jn_diff hF n (by omega) v hv'
    set r := s1 n * (2 * π * qq n) with hr
    set x := C0 * Real.exp (-(1 / (32 * π ^ 2)) * v ^ 2) with hx
    have b3 : ‖Jn F n v‖ ≤ x + r := by
      calc ‖Jn F n v‖ = ‖(Jn F n v - ∫ u, H F n v u) + ∫ u, H F n v u‖ := by congr 1; ring
        _ ≤ r + x := (norm_add_le _ _).trans (add_le_add b2 b1)
        _ = x + r := add_comm _ _
    have b4 : ‖Jn F n v‖ ^ 2 ≤ 2 * x ^ 2 + 2 * r ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) b3 2
      nlinarith [sq_nonneg (x - r)]
    have hx2 : x ^ 2 = C0 ^ 2 * Real.exp (-(1 / (16 * π ^ 2)) * v ^ 2) := by
      rw [hx, mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; field_simp; ring
    have hv2 : v ^ 2 ≤ 9/4 * n := by
      rw [← sq_abs]
      calc |v| ^ 2 ≤ (3/2 * s1 n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hv' 2
        _ = 9/4 * n := by rw [mul_pow, hsq]; norm_num
    have hr2 : r ^ 2 ≤ (1 + v ^ 2)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity)]
      have e1 : r ^ 2 = n * (4 * π ^ 2 * qq n ^ 2) := by rw [hr, mul_pow, hsq]; ring
      rw [e1]
      have h2 : 0 ≤ 4 * π ^ 2 * qq n ^ 2 := by positivity
      calc (n:ℝ) * (4 * π ^ 2 * qq n ^ 2) * (1 + v ^ 2) ≤ n * (4 * π ^ 2 * qq n ^ 2) * (13/4 * n) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 13 * π ^ 2 * (n * qq n) ^ 2 := by ring
        _ ≤ 1 := h1.le
    rw [hx2] at b4
    linarith
  · rw [Set.indicator_of_notMem hv, norm_zero]
    have : 0 ≤ C0 ^ 2 := sq_nonneg _
    positivity

lemma Kn_int : Tendsto (fun n => ∫ v, Kn F n v) atTop (𝓝 ((8 * π * Real.sqrt (48 * π) : ℝ) : ℂ)) := by
  have hp := Real.pi_pos
  have hlim : ∫ v : ℝ, (8 * π * Real.exp (-(1/48) * v ^ 2)) = 8 * π * Real.sqrt (48 * π) := by
    rw [integral_const_mul, integral_gaussian]; congr 2; ring
  rw [← hlim, ← integral_complex_ofReal]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun v => 2 * C0 ^ 2 * Real.exp (-(1 / (16 * π ^ 2)) * v ^ 2) + 2 * (1 + v ^ 2)⁻¹) ?_ ?_ ?_
    (Eventually.of_forall (Kn_lim hF))
  · refine Eventually.of_forall fun n => ?_
    unfold Kn
    refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioc
    have hc := In_cont hF n
    have : Continuous fun v => Jn F n v ^ 2 := by unfold Jn; fun_prop
    exact this.aestronglyMeasurable
  · exact (Kn_bound hF).mono fun n h => Eventually.of_forall h
  · exact ((integrable_exp_neg_mul_sq (by positivity)).const_mul _).add (integrable_inv_one_add_sq.const_mul 2)

lemma total : Tendsto (fun n : ℕ => ((n * s2 n : ℝ) : ℂ) * ∫ θ in (-π)..π, In F n θ ^ 2) atTop
    (𝓝 ((8 * π * Real.sqrt (48 * π) : ℝ) : ℂ)) := by
  have hp := Real.pi_gt_three
  have hfar : Tendsto (fun n : ℕ => (n * s2 n : ℝ) * (2 * ((2 * π * qq n) ^ 2 * π))) atTop (𝓝 0) := by
    have h := ((qq_small 2).pow 2).const_mul (8 * π ^ 3)
    norm_num at h
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ h
    · have : 0 ≤ s2 n := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
      positivity
    · filter_upwards [eventually_gt_atTop 0] with n hn
      have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h1 : s1 n ≤ n := by unfold s1; rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have h2 : (n * s2 n : ℝ) ≤ n ^ 4 := by
        have : s2 n = n * s1 n := rfl
        rw [this]
        have hn2 : (n:ℝ) ^ 3 ≤ n ^ 4 := pow_le_pow_right₀ hn1 (by norm_num)
        nlinarith [sq_nonneg (n:ℝ)]
      calc _ ≤ (n:ℝ) ^ 4 * (2 * ((2 * π * qq n) ^ 2 * π)) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
  have hd : Tendsto (fun n : ℕ => ((n * s2 n : ℝ) : ℂ) * (∫ θ in (-π)..π, In F n θ ^ 2) - ∫ v, Kn F n v) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hfar
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hs := s1_pos n hn
    have hs2 := s2_pos n hn
    have hsq := s1_sq n
    set δ := 3 / (2 * (n:ℝ)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδp : δ ≤ 3/2 := by rw [hδ, div_le_iff₀ (by positivity)]; linarith
    have hc : Continuous fun θ => In F n θ ^ 2 := (In_cont hF n).pow 2
    have hi : ∀ a b, IntervalIntegrable (fun θ => In F n θ ^ 2) volume a b := fun a b => hc.intervalIntegrable a b
    have hK : ∫ v, Kn F n v = ((n * s2 n : ℝ) : ℂ) * ∫ θ in (-δ)..δ, In F n θ ^ 2 := by
      unfold Kn
      rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
      have := intervalIntegral.integral_comp_div (a := -(3/2 * s1 n)) (b := 3/2 * s1 n) (fun θ => In F n θ ^ 2) hs2.ne'
      have b1 : 3/2 * s1 n / s2 n = δ := by
        have : s2 n = n * s1 n := rfl
        rw [this, hδ]; field_simp
      rw [neg_div, b1, Complex.real_smul] at this
      have e : ∀ v, Jn F n v ^ 2 = (n:ℂ) * In F n (v / s2 n) ^ 2 := by
        intro v
        unfold Jn
        rw [mul_pow, ← Complex.ofReal_pow, hsq]; simp
      simp only [e]
      rw [intervalIntegral.integral_const_mul, this]
      push_cast; ring
    have hsplit : ∫ θ in (-π)..π, In F n θ ^ 2 = (∫ θ in (-π)..(-δ), In F n θ ^ 2) +
        (∫ θ in (-δ)..δ, In F n θ ^ 2) + ∫ θ in δ..π, In F n θ ^ 2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    have b1 : ‖∫ θ in (-π)..(-δ), In F n θ ^ 2‖ ≤ (2 * π * qq n) ^ 2 * |-δ - -π| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Set.uIoc_of_le (by linarith)] at hθ
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (In_far hF n hn θ (abs_le.2 ⟨hθ.1.le, by linarith [hθ.2]⟩) ?_) 2
      rw [abs_of_nonpos (by linarith [hθ.2])]; linarith [hθ.2]
    have b2 : ‖∫ θ in δ..π, In F n θ ^ 2‖ ≤ (2 * π * qq n) ^ 2 * |π - δ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
      rw [Set.uIoc_of_le (by linarith)] at hθ
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) (In_far hF n hn θ (abs_le.2 ⟨by linarith [hθ.1], hθ.2⟩) ?_) 2
      rw [abs_of_nonneg (by linarith [hθ.1])]; exact hθ.1.le
    rw [abs_of_nonneg (by linarith)] at b1 b2
    rw [hK, ← mul_sub, hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e : (∫ θ in (-π)..(-δ), In F n θ ^ 2) + (∫ θ in (-δ)..δ, In F n θ ^ 2) + (∫ θ in δ..π, In F n θ ^ 2) -
        (∫ θ in (-δ)..δ, In F n θ ^ 2) = (∫ θ in (-π)..(-δ), In F n θ ^ 2) + ∫ θ in δ..π, In F n θ ^ 2 := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have : 0 ≤ (2 * π * qq n) ^ 2 := sq_nonneg _
    nlinarith
  have := hd.add (Kn_int hF)
  rw [zero_add] at this
  exact this.congr fun n => by ring

end

/-! ### the two families -/

noncomputable def F1 (n : ℕ) (ψ θ : ℝ) : ℂ := Complex.exp (Complex.I * (((n:ℝ) / 2 - ((n/2 : ℕ) : ℝ)) * ψ : ℝ)) * (hh n ψ θ : ℂ)
noncomputable def F2 (n : ℕ) (ψ θ : ℝ) : ℂ := ((|hh n ψ θ| : ℝ) : ℂ)

lemma fam1 : Fam F1 where
  cont n := by
    unfold F1
    have := hh_cont n
    fun_prop
  norm n ψ θ := by unfold F1; rw [norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  lim u v := by
    have h1 := (Complex.continuous_ofReal.tendsto _).comp (clt u v)
    have h2 : Tendsto (fun n : ℕ => ((n:ℝ) / 2 - ((n/2 : ℕ) : ℝ)) * (u / s1 n)) atTop (𝓝 0) := by
      have hz : Tendsto (fun n : ℕ => |u| / s1 n) atTop (𝓝 0) := s1_top.const_div_atTop _
      refine squeeze_zero_norm' ?_ hz
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hs := s1_pos n hn
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hs]
      have : |(n:ℝ) / 2 - ((n/2 : ℕ) : ℝ)| ≤ 1 := by
        have a1 : 2 * (n/2) ≤ n := Nat.mul_div_le n 2
        have a2 : n < 2 * (n/2) + 2 := by omega
        have b1 : 2 * ((n/2 : ℕ) : ℝ) ≤ n := by exact_mod_cast a1
        have b2 : (n:ℝ) < 2 * ((n/2 : ℕ) : ℝ) + 2 := by exact_mod_cast a2
        rw [abs_le]; constructor <;> linarith
      exact mul_le_of_le_one_left (by positivity) this
    have h3 : Tendsto (fun n : ℕ => Complex.exp (Complex.I * (((n:ℝ) / 2 - ((n/2 : ℕ) : ℝ)) * (u / s1 n) : ℝ))) atTop (𝓝 1) := by
      have := ((Complex.continuous_ofReal.tendsto _).comp h2).const_mul Complex.I
      have := this.cexp
      simpa using this
    have := h3.mul h1
    rw [one_mul] at this
    exact this

lemma fam2 : Fam F2 where
  cont n := by
    unfold F2
    have := hh_cont n
    fun_prop
  norm n ψ θ := by unfold F2; rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
  lim u v := by
    have h := (clt u v).abs
    rw [abs_of_pos (Real.exp_pos _)] at h
    exact (Complex.continuous_ofReal.tendsto _).comp h

lemma In1 (n : ℕ) (θ : ℝ) : In F1 n θ = J n (n/2) θ := rfl
lemma In2 (n : ℕ) (θ : ℝ) : In F2 n θ = (B n θ : ℂ) := by
  unfold In F2 B; rw [intervalIntegral.integral_ofReal]

/-! ### the peak -/

open OMA.S_oeis_a277346

lemma norm_ev (n k : ℕ) (hk : k ≤ n) (θ : ℝ) : ‖ev (gaussian n k) (X θ)‖ ≤ 2 ^ n / (2 * π) * B n θ := by
  have hp := Real.pi_pos
  have h := congrArg norm (gauss_int n k hk θ)
  have hX : ‖X θ‖ = 1 := norm_I θ
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, hX, one_pow, one_mul, norm_I, mul_one, norm_pow] at h
  have h2 : ‖(2:ℂ)‖ = 2 := by simp
  have h3 : ‖(π:ℂ)‖ = π := by rw [Complex.norm_real, Real.norm_of_nonneg hp.le]
  rw [h2, h3] at h
  have hJ := J_le n k θ
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ‖ev (gaussian n k) (X θ)‖ * (2 * π) = 2 ^ n * ‖J n k θ‖ := by rw [← h]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hJ (by positivity)

lemma B_cont (n : ℕ) : Continuous (B n) := by
  have h := (Complex.continuous_re).comp (In_cont fam2 n)
  refine h.congr fun θ => ?_
  simp [In2]

lemma upper (n k m : ℕ) (hk : k ≤ n) : (((gaussian n k) ^ 2).coeff m : ℝ) * (8 * π ^ 3) ≤ 4 ^ n * ∫ θ in (-π)..π, B n θ ^ 2 := by
  have hp := Real.pi_pos
  have h := congrArg norm (coeff_int ((gaussian n k) ^ 2) m)
  have h1 := intervalIntegral.norm_integral_le_integral_norm (f := fun θ : ℝ => ev ((gaussian n k) ^ 2) (X θ) *
    Complex.exp (-(Complex.I * (m:ℤ) * θ))) (μ := volume) (show -π ≤ π by linarith)
  rw [h] at h1
  have e1 : ‖(2 * π * (((gaussian n k) ^ 2).coeff m : ℂ) : ℂ)‖ = 2 * π * (((gaussian n k) ^ 2).coeff m : ℝ) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hp.le]; simp
  rw [e1] at h1
  have hev : ∀ θ : ℝ, ev ((gaussian n k) ^ 2) (X θ) = ev (gaussian n k) (X θ) ^ 2 := by
    intro θ; unfold ev; rw [Polynomial.eval₂_pow]
  have h2 : ∫ θ in (-π)..π, ‖ev ((gaussian n k) ^ 2) (X θ) * Complex.exp (-(Complex.I * (m:ℤ) * θ))‖ ≤
      ∫ θ in (-π)..π, (2 ^ n / (2 * π)) ^ 2 * B n θ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      have := ev_cont ((gaussian n k) ^ 2)
      fun_prop
    · have := B_cont n
      exact Continuous.intervalIntegrable (by fun_prop) _ _
    · intro θ _
      have e2 : ‖Complex.exp (-(Complex.I * (m:ℤ) * θ))‖ = 1 := by
        rw [show -(Complex.I * ((m:ℤ):ℂ) * (θ:ℂ)) = Complex.I * ((-(m * θ) : ℝ) : ℂ) by push_cast; ring, norm_I]
      rw [norm_mul, e2, mul_one, hev, norm_pow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_ev n k hk θ) 2
  rw [intervalIntegral.integral_const_mul] at h2
  have h3 := h1.trans h2
  have e3 : (2 ^ n / (2 * π)) ^ 2 * (∫ θ in (-π)..π, B n θ ^ 2) = (4 ^ n * ∫ θ in (-π)..π, B n θ ^ 2) / (4 * π ^ 2) := by
    have : (4:ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; field_simp; ring
  rw [e3, le_div_iff₀ (by positivity)] at h3
  linarith

lemma mid (n : ℕ) : ((((gaussian n (n/2)) ^ 2).coeff ((n/2) * (n - n/2)) : ℝ) : ℂ) * (8 * π ^ 3) =
    4 ^ n * ∫ θ in (-π)..π, J n (n/2) θ ^ 2 := by
  have hp := Real.pi_pos
  set k := n/2 with hk
  have hkn : k ≤ n := Nat.div_le_self n 2
  have h := coeff_int ((gaussian n k) ^ 2) (k * (n-k))
  have hev : ∀ θ : ℝ, ev ((gaussian n k) ^ 2) (X θ) = ev (gaussian n k) (X θ) ^ 2 := by
    intro θ; unfold ev; rw [Polynomial.eval₂_pow]
  have key : ∀ θ : ℝ, ev ((gaussian n k) ^ 2) (X θ) * Complex.exp (-(Complex.I * ((k * (n-k) : ℕ):ℤ) * θ)) =
      (4 ^ n / (4 * π ^ 2) : ℂ) * J n k θ ^ 2 := by
    intro θ
    rw [hev]
    have g0 := gauss_int n k hkn θ
    have hpi : (π:ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hX0 : X θ ≠ 0 := Complex.exp_ne_zero _
    have g2 : (2 * π * (X θ ^ (k.choose 2) * ev (gaussian n k) (X θ))) ^ 2 =
        (2 ^ n * Complex.exp (Complex.I * (k * (((n:ℝ) - 1) / 2) * θ : ℝ)) * J n k θ) ^ 2 := by rw [g0]
    have c1 : X θ ^ (k.choose 2) ^ 1 = X θ ^ (k.choose 2) := by rw [pow_one]
    have c2 : (X θ ^ (k.choose 2)) ^ 2 = Complex.exp (Complex.I * ((k * (k-1) : ℝ) * θ : ℝ)) := by
      rw [← pow_mul, X_pow]
      congr 1
      have : (k.choose 2 * 2 : ℕ) = k * (k-1) := by rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
      rw [this]
      rcases k.eq_zero_or_pos with h0 | h0
      · rw [h0]; simp
      · rw [Nat.cast_mul, Nat.cast_sub h0]; push_cast; ring
    have c3 : Complex.exp (Complex.I * (k * (((n:ℝ) - 1) / 2) * θ : ℝ)) ^ 2 =
        Complex.exp (Complex.I * ((k * (k-1) : ℝ) * θ : ℝ)) * Complex.exp (Complex.I * ((k * (n-k) : ℝ) * θ : ℝ)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have c4 : Complex.exp (-(Complex.I * ((k * (n-k) : ℕ):ℤ) * θ)) * Complex.exp (Complex.I * ((k * (n-k) : ℝ) * θ : ℝ)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1
      rw [Nat.cast_mul, Nat.cast_sub hkn]; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, c2, c3] at g2
    have hE : Complex.exp (Complex.I * ((k * (k-1) : ℝ) * θ : ℝ)) ≠ 0 := Complex.exp_ne_zero _
    have g3 : 4 * π ^ 2 * ev (gaussian n k) (X θ) ^ 2 = 4 ^ n * Complex.exp (Complex.I * ((k * (n-k) : ℝ) * θ : ℝ)) * J n k θ ^ 2 := by
      apply mul_left_cancel₀ hE
      have h4 : ((2:ℂ) ^ n) ^ 2 = 4 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h4] at g2
      linear_combination g2
    have hfin : 4 * π ^ 2 * (ev (gaussian n k) (X θ) ^ 2 * Complex.exp (-(Complex.I * ((k * (n-k) : ℕ):ℤ) * θ))) =
        4 ^ n * J n k θ ^ 2 := by
      linear_combination Complex.exp (-(Complex.I * ((k * (n-k) : ℕ):ℤ) * θ)) * g3 + 4 ^ n * J n k θ ^ 2 * c4
    field_simp
    linear_combination hfin
  simp only [key] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hpi : (π:ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have : 4 ^ n * ∫ θ in (-π)..π, J n k θ ^ 2 = (4 * π ^ 2) * ((4 ^ n / (4 * π ^ 2) : ℂ) * ∫ θ in (-π)..π, J n k θ ^ 2) := by
    field_simp
  rw [this, h]; push_cast; ring

lemma peak_upper (n : ℕ) : (peak n : ℝ) * (8 * π ^ 3) ≤ 4 ^ n * ∫ θ in (-π)..π, B n θ ^ 2 := by
  have hp := Real.pi_pos
  have h0 := upper n 0 0 (by omega)
  have : ∀ m : ℕ, (∃ k ∈ range (n+1), ∃ i, m = ((gaussian n k) ^ 2).coeff i) ∨ m = 0 →
      (m : ℝ) * (8 * π ^ 3) ≤ 4 ^ n * ∫ θ in (-π)..π, B n θ ^ 2 := by
    rintro m (⟨k, hk, i, rfl⟩ | rfl)
    · exact upper n k i (by have := mem_range.1 hk; omega)
    · refine le_trans ?_ h0
      rw [Nat.cast_zero, zero_mul]; positivity
  apply this
  obtain ⟨k, hk, hk2⟩ := exists_mem_eq_sup (range (n+1)) (by simp) (fun k => ((gaussian n k) ^ 2).support.sup ((gaussian n k) ^ 2).coeff)
  have hpk : peak n = ((gaussian n k) ^ 2).support.sup ((gaussian n k) ^ 2).coeff := hk2
  by_cases hne : ((gaussian n k) ^ 2).support.Nonempty
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_sup _ hne ((gaussian n k) ^ 2).coeff
    exact Or.inl ⟨k, hk, i, by rw [hpk, hi]⟩
  · right
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hpk, hne]; rfl

lemma peak_lower (n : ℕ) : ((gaussian n (n/2)) ^ 2).coeff ((n/2) * (n - n/2)) ≤ peak n := by
  have h1 : ((gaussian n (n/2)) ^ 2).coeff ((n/2) * (n - n/2)) ≤ ((gaussian n (n/2)) ^ 2).support.sup ((gaussian n (n/2)) ^ 2).coeff := by
    by_cases h : (n/2) * (n - n/2) ∈ ((gaussian n (n/2)) ^ 2).support
    · exact le_sup (f := ((gaussian n (n/2)) ^ 2).coeff) h
    · rw [Polynomial.notMem_support_iff.1 h]; exact Nat.zero_le _
  refine h1.trans ?_
  unfold peak
  exact le_sup (f := fun k => ((gaussian n k) ^ 2).support.sup ((gaussian n k) ^ 2).coeff) (mem_range.2 (by omega))

lemma peak_lim : Tendsto (fun n : ℕ => (n * s2 n) * ((peak n : ℝ) * (8 * π ^ 3) / 4 ^ n)) atTop (𝓝 (8 * π * Real.sqrt (48 * π))) := by
  have hp := Real.pi_pos
  have t1 := (Complex.continuous_re.tendsto _).comp (total fam1)
  have t2 := (Complex.continuous_re.tendsto _).comp (total fam2)
  rw [Complex.ofReal_re] at t1 t2
  have hs : ∀ n : ℕ, 0 ≤ (n * s2 n : ℝ) := fun n => mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le t1 t2 ?_ ?_
  · intro n
    simp only [Function.comp, In1]
    rw [Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hs n)
    have h := mid n
    have h' : (∫ θ in (-π)..π, J n (n/2) θ ^ 2) =
        (((((gaussian n (n/2)) ^ 2).coeff ((n/2) * (n - n/2)) : ℝ) * (8 * π ^ 3) / 4 ^ n : ℝ) : ℂ) := by
      push_cast at h ⊢
      rw [h]; field_simp
    rw [h', Complex.ofReal_re]
    have hl : (((gaussian n (n/2)) ^ 2).coeff ((n/2) * (n - n/2)) : ℝ) ≤ peak n := by exact_mod_cast peak_lower n
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity)
  · intro n
    simp only [Function.comp, In2]
    rw [Complex.re_ofReal_mul]
    refine mul_le_mul_of_nonneg_left ?_ (hs n)
    have e : ∫ θ in (-π)..π, ((B n θ : ℂ)) ^ 2 = ((∫ θ in (-π)..π, B n θ ^ 2 : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      beta_reduce; push_cast; rfl
    rw [e, Complex.ofReal_re, div_le_iff₀ (by positivity)]
    have := peak_upper n
    linarith

end GaussSq

open GaussSq Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a277346.main := by
  have hp := Real.pi_pos
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have h := peak_lim.div_const (8 * Real.pi * Real.sqrt (48 * Real.pi))
    rw [div_self (by positivity)] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Pi.div_apply]
    have e1 : Real.rpow Real.pi (3/2) = Real.pi * Real.sqrt Real.pi := by
      show Real.pi ^ (3/2 : ℝ) = _
      rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hp, Real.rpow_one, Real.sqrt_eq_rpow]
    have e2 : Real.rpow (n:ℝ) (5/2) = n ^ 2 * Real.sqrt n := by
      show (n:ℝ) ^ (5/2 : ℝ) = _
      rw [show (5/2 : ℝ) = 2 + 1/2 by norm_num, Real.rpow_add hn0, Real.sqrt_eq_rpow]
      norm_num
    have e3 : Real.sqrt (48 * Real.pi) = 4 * Real.sqrt 3 * Real.sqrt Real.pi := by
      rw [show (48:ℝ) * Real.pi = 4 ^ 2 * (3 * Real.pi) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul (by norm_num)]; ring
    have e4 : (2:ℝ) ^ (2*n+2) = 4 * 4 ^ n := by rw [pow_add, pow_mul]; norm_num; ring
    have e5 : s2 n = n * Real.sqrt n := rfl
    rw [e1, e2, e3, e4, e5]
    have h1 : Real.sqrt Real.pi ≠ 0 := by positivity
    have h2 : Real.sqrt 3 ≠ 0 := by positivity
    have h3 : Real.sqrt n ≠ 0 := by positivity
    have h4 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hp.le
    field_simp
    try (rw [show Real.sqrt Real.pi ^ 2 = Real.pi from Real.sq_sqrt hp.le])
    try ring
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast hn
    have a1 : 0 < Real.rpow Real.pi (3/2) := Real.rpow_pos_of_pos hp _
    have a2 : 0 < Real.rpow (n:ℝ) (5/2) := Real.rpow_pos_of_pos hn0 _
    positivity
