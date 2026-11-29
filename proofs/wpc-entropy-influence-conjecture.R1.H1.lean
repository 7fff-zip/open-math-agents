import OMAReductions.R_wpc_entropy_influence_conjecture_R1

/-!
# Level-weight entropy bound (step H1 of the entropy-influence reduction R1)

For every Boolean `f` on `n` bits, with `W k` the Fourier weight at level `k`,
`∑ k, W k * log₂ (1 / W k) ≤ 5 * I(f)` (O'Donnell-Wright-Zhou 2011, here with constant 5).

Outline.
* Subsets `S` of coordinates are encoded by indicator vectors `s : Fin n → Bool`, so sums over
  subsets and sums over points of the cube are split along the first coordinate by the same
  lemma (`sum_cons`). This gives the Fourier recursion (`coef_cons`), Parseval for real-valued
  functions (`parseval`) and `I(g) = (I(g₀) + I(g₁)) / 2 + E[((g₀ - g₁) / 2) ^ 2]` (`infl_succ`).
* Edge-isoperimetric inequality `I(f) ≥ 2 p log₂ (1 / p)`, `p = Pr[f = true]` (`iso`), by induction
  on `n`; the real inequality closing the induction (`key_ineq`) is concavity of binary entropy.
* Entropy calculus (`level_bound`): comparing `W` with the reference weights `δ 2^{-k}`,
  `δ = 1 - W 0`, gives `∑ W k ln (1 / W k) ≤ δ + I ln 2 + δ ln (1 / δ)`; then `δ ≤ I` (`poincare`)
  and `δ ln (1 / δ) ≤ 2 I ln 2` (`delta_log_le'`, from `iso` applied to `f` and to its negation).
-/

namespace OMA.FEIH1

open OMA.S_wpc_entropy_influence_conjecture OMA.R_wpc_entropy_influence_conjecture_R1

/-- The character indexed by the indicator vector `s`. -/
noncomputable def chi {n : ℕ} (s x : Fin n → Bool) : ℝ := ∏ i, sgn (s i && x i)

/-- Uniform average over the cube. -/
noncomputable def avg {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := (∑ x, g x) / 2 ^ n

/-- Fourier coefficient of a real-valued function, indexed by an indicator vector. -/
noncomputable def coef {n : ℕ} (g : (Fin n → Bool) → ℝ) (s : Fin n → Bool) : ℝ :=
  avg (fun x => g x * chi s x)

/-- Size of the set with indicator vector `s`. -/
noncomputable def cnt {n : ℕ} (s : Fin n → Bool) : ℝ := ∑ i, (if s i then (1 : ℝ) else 0)

/-- Total influence of a real-valued function. -/
noncomputable def infl {n : ℕ} (g : (Fin n → Bool) → ℝ) : ℝ := ∑ s, cnt s * coef g s ^ 2

lemma sum_cons {n : ℕ} (G : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, G x = ∑ y : Fin n → Bool,
      (G (Fin.cons false y : Fin (n + 1) → Bool) + G (Fin.cons true y : Fin (n + 1) → Bool)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) G, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Fin.consEquiv, add_comm]

lemma chi_cons {n : ℕ} (b c : Bool) (t y : Fin n → Bool) :
    chi (Fin.cons b t : Fin (n + 1) → Bool) (Fin.cons c y : Fin (n + 1) → Bool)
      = sgn (b && c) * chi t y := by
  simp [chi, Fin.prod_univ_succ]

lemma cnt_cons {n : ℕ} (b : Bool) (t : Fin n → Bool) :
    cnt (Fin.cons b t : Fin (n + 1) → Bool) = (if b then (1 : ℝ) else 0) + cnt t := by
  unfold cnt
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma avg_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    avg g = (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
      avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 := by
  simp only [avg]
  rw [sum_cons, Finset.sum_add_distrib, pow_succ]
  field_simp

lemma avg_const_mul {n : ℕ} (c : ℝ) (g : (Fin n → Bool) → ℝ) :
    avg (fun x => c * g x) = c * avg g := by
  simp only [avg]
  rw [← Finset.mul_sum, mul_div_assoc]

lemma avg_add {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg (fun x => g x + h x) = avg g + avg h := by
  simp only [avg]
  rw [Finset.sum_add_distrib, add_div]

lemma avg_mono {n : ℕ} (g h : (Fin n → Bool) → ℝ) (hgh : ∀ x, g x ≤ h x) : avg g ≤ avg h := by
  simp only [avg]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hgh x) (by positivity)

lemma avg_const {n : ℕ} (c : ℝ) : avg (fun _ : Fin n → Bool => c) = c := by
  simp [avg]

lemma coef_cons {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) (b : Bool) (t : Fin n → Bool) :
    coef g (Fin.cons b t : Fin (n + 1) → Bool) =
      (coef (fun y : Fin n → Bool => g (Fin.cons false y)) t +
        sgn b * coef (fun y : Fin n → Bool => g (Fin.cons true y)) t) / 2 := by
  unfold coef
  rw [avg_succ, ← avg_const_mul]
  simp only [chi_cons]
  congr 2
  · congr 1
    funext y
    simp [sgn]
  · congr 1
    funext y
    simp
    ring

lemma coef_half_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) (t : Fin n → Bool) :
    coef (fun y => (g y - h y) / 2) t = (coef g t - coef h t) / 2 := by
  unfold coef
  have e : (fun x => (g x - h x) / 2 * chi t x) =
      fun x => (1 / 2 : ℝ) * (g x * chi t x) + (-1 / 2 : ℝ) * (h x * chi t x) := by
    funext x; ring
  rw [e, avg_add, avg_const_mul, avg_const_mul]
  ring

lemma parseval : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ),
    ∑ s, coef g s ^ 2 = avg (fun x => g x ^ 2) := by
  intro n
  induction n with
  | zero =>
    intro g
    simp [coef, avg, chi]
  | succ n ih =>
    intro g
    rw [sum_cons, avg_succ, ← ih, ← ih, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [coef_cons, coef_cons]
    simp [sgn]
    ring

lemma infl_succ {n : ℕ} (g : (Fin (n + 1) → Bool) → ℝ) :
    infl g = (infl (fun y : Fin n → Bool => g (Fin.cons false y)) +
        infl (fun y : Fin n → Bool => g (Fin.cons true y))) / 2 +
      avg (fun y : Fin n → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2) := by
  rw [← parseval]
  unfold infl
  rw [sum_cons, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coef_cons, coef_cons, cnt_cons, cnt_cons, coef_half_sub]
  simp [sgn]
  ring

lemma binEntropy_ge (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    2 * x * Real.log 2 ≤ Real.binEntropy x := by
  have hc := Real.strictConcave_binEntropy.concaveOn.2
  have h := @hc (0 : ℝ) (by constructor <;> norm_num) (2⁻¹ : ℝ) (by constructor <;> norm_num)
    (1 - 2 * x) (2 * x) (by linarith) (by linarith) (by ring)
  simp only [smul_eq_mul, Real.binEntropy_zero, Real.binEntropy_two_inv] at h
  have e : (1 - 2 * x) * 0 + 2 * x * 2⁻¹ = x := by ring
  rw [e] at h
  linarith

lemma key_ineq (a b : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) :
    2 * Real.negMulLog ((a + b) / 2) ≤
      Real.negMulLog a + Real.negMulLog b + (a - b) * Real.log 2 := by
  rcases hb.eq_or_lt with h | hb'
  · subst h
    rcases hab.eq_or_lt with h | ha
    · subst h; simp
    · simp only [add_zero, Real.negMulLog_zero, sub_zero]
      unfold Real.negMulLog
      rw [Real.log_div ha.ne' two_ne_zero]
      linarith
  · have ha : 0 < a := lt_of_lt_of_le hb' hab
    have hs : 0 < a + b := by linarith
    have hx := binEntropy_ge (b / (a + b)) (by positivity) (by rw [div_le_iff₀ hs]; linarith)
    have e1 : 1 - b / (a + b) = a / (a + b) := by field_simp; ring
    unfold Real.binEntropy at hx
    rw [e1, Real.log_inv, Real.log_inv, Real.log_div hb'.ne' hs.ne',
      Real.log_div ha.ne' hs.ne'] at hx
    unfold Real.negMulLog
    rw [Real.log_div hs.ne' two_ne_zero]
    have hx' := mul_le_mul_of_nonneg_left hx hs.le
    have e2 : (a + b) * (2 * (b / (a + b)) * Real.log 2) = 2 * b * Real.log 2 := by field_simp
    have e3 : (a + b) * (b / (a + b) * -(Real.log b - Real.log (a + b)) +
        a / (a + b) * -(Real.log a - Real.log (a + b))) =
        (a + b) * Real.log (a + b) - a * Real.log a - b * Real.log b := by
      field_simp; ring
    rw [e2, e3] at hx'
    linarith

lemma key_ineq_abs (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a - b ≤ t) (h2 : b - a ≤ t) :
    2 * Real.negMulLog ((a + b) / 2) ≤
      Real.negMulLog a + Real.negMulLog b + t * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases le_total b a with h | h
  · have := key_ineq a b hb h
    nlinarith
  · have := key_ineq b a ha h
    rw [add_comm b a] at this
    nlinarith

lemma gibbs (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (1 / x) ≤ x * Real.log (1 / y) + (y - x) := by
  rcases hx.eq_or_lt with h | h
  · subst h; simp; exact hy.le
  · have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy h)
    have h2 : Real.log (1 / x) = Real.log (1 / y) + Real.log (y / x) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [h2, mul_add]
    have h4 : x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : x * (y / x - 1) = y - x := by field_simp
    linarith

lemma delta_log_le (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    (4 * q * (1 - q)) * Real.log (1 / (4 * q * (1 - q))) ≤ 4 * Real.negMulLog q := by
  rcases hq0.eq_or_lt with h | hq
  · subst h; simp
  · have hd0 : 0 < 4 * q * (1 - q) := by nlinarith
    have hd1 : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * q)]
    have hdq : q ≤ 4 * q * (1 - q) := by nlinarith
    have hd4 : 4 * q * (1 - q) ≤ 4 * q := by nlinarith
    have hl0 : 0 ≤ Real.log (1 / (4 * q * (1 - q))) :=
      Real.log_nonneg (by rw [le_div_iff₀ hd0]; linarith)
    have hl1 : Real.log (1 / (4 * q * (1 - q))) ≤ Real.log (1 / q) :=
      Real.log_le_log (by positivity) (one_div_le_one_div_of_le hq hdq)
    have e : Real.log (1 / q) = - Real.log q := by rw [one_div, Real.log_inv]
    unfold Real.negMulLog
    calc (4 * q * (1 - q)) * Real.log (1 / (4 * q * (1 - q)))
        ≤ 4 * q * Real.log (1 / (4 * q * (1 - q))) := mul_le_mul_of_nonneg_right hd4 hl0
      _ ≤ 4 * q * Real.log (1 / q) := mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ = 4 * (-q * Real.log q) := by rw [e]; ring

lemma delta_log_le' (m I : ℝ) (hm : m ^ 2 ≤ 1)
    (h1 : 2 * Real.negMulLog ((1 - m) / 2) ≤ I * Real.log 2)
    (h2 : 2 * Real.negMulLog ((1 + m) / 2) ≤ I * Real.log 2) :
    (1 - m ^ 2) * Real.log (1 / (1 - m ^ 2)) ≤ 2 * (I * Real.log 2) := by
  have hm1 : m ≤ 1 := by nlinarith
  have hm2 : -1 ≤ m := by nlinarith
  rcases le_total 0 m with h | h
  · have := delta_log_le ((1 - m) / 2) (by linarith) (by linarith)
    have e : 4 * ((1 - m) / 2) * (1 - (1 - m) / 2) = 1 - m ^ 2 := by ring
    rw [e] at this
    linarith
  · have := delta_log_le ((1 + m) / 2) (by linarith) (by linarith)
    have e : 4 * ((1 + m) / 2) * (1 - (1 + m) / 2) = 1 - m ^ 2 := by ring
    rw [e] at this
    linarith

lemma geom_half (n : ℕ) : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1) = 1 - (1 / 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma poincare (n : ℕ) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (hsum : ∑ k ∈ Finset.range (n + 1), W k = 1) :
    1 - W 0 ≤ ∑ k ∈ Finset.range (n + 1), W k * (k : ℝ) := by
  rw [Finset.sum_range_succ'] at hsum ⊢
  have hd : ∑ k ∈ Finset.range n, W (k + 1) = 1 - W 0 := by linarith
  rw [← hd]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  refine Finset.sum_le_sum fun k _ => ?_
  have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  nlinarith [hW (k + 1)]

lemma level_bound (n : ℕ) (W : ℕ → ℝ) (hW : ∀ k, 0 ≤ W k)
    (hsum : ∑ k ∈ Finset.range (n + 1), W k = 1) :
    ∑ k ∈ Finset.range (n + 1), W k * Real.log (1 / W k) ≤
      (1 - W 0) + (∑ k ∈ Finset.range (n + 1), W k * (k : ℝ)) * Real.log 2
        + (1 - W 0) * Real.log (1 / (1 - W 0)) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [Finset.sum_range_succ'] at hsum ⊢
  rw [Finset.sum_range_succ' (fun k => W k * (k : ℝ))]
  have hd : ∑ k ∈ Finset.range n, W (k + 1) = 1 - W 0 := by linarith
  have h0 : W 0 * Real.log (1 / W 0) ≤ 1 - W 0 := by
    have := gibbs (W 0) 1 (hW 0) one_pos
    simpa using this
  have hI : 0 ≤ ∑ k ∈ Finset.range n, W (k + 1) * ((k + 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hW _) (by positivity)
  simp only [Nat.cast_zero, mul_zero, add_zero]
  rcases (Finset.sum_nonneg fun k _ => hW (k + 1) :
    0 ≤ ∑ k ∈ Finset.range n, W (k + 1)).eq_or_lt with hz | hpos
  · have hall : ∀ k ∈ Finset.range n, W (k + 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hW (k + 1)).mp hz.symm
    have hS : ∑ k ∈ Finset.range n, W (k + 1) * Real.log (1 / W (k + 1)) = 0 :=
      Finset.sum_eq_zero fun k hk => by rw [hall k hk]; simp
    have hd0 : 1 - W 0 = 0 := by linarith
    rw [hS, hd0]
    simp only [zero_mul, zero_add, add_zero]
    nlinarith
  · have hδpos : 0 < 1 - W 0 := by rw [← hd]; exact hpos
    have hterm : ∀ k ∈ Finset.range n, W (k + 1) * Real.log (1 / W (k + 1)) ≤
        W (k + 1) * (Real.log (1 / (1 - W 0)) + ((k + 1 : ℕ) : ℝ) * Real.log 2) +
          ((1 - W 0) * (1 / 2) ^ (k + 1) - W (k + 1)) := by
      intro k _
      have := gibbs (W (k + 1)) ((1 - W 0) * (1 / 2) ^ (k + 1)) (hW _) (by positivity)
      have e : Real.log (1 / ((1 - W 0) * (1 / 2) ^ (k + 1))) =
          Real.log (1 / (1 - W 0)) + ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [one_div, mul_inv, Real.log_mul (by positivity) (by positivity), one_div, ← inv_pow,
          one_div, inv_inv, Real.log_pow]
      rw [e] at this
      exact this
    have hs := Finset.sum_le_sum hterm
    have e : ∑ k ∈ Finset.range n,
        (W (k + 1) * (Real.log (1 / (1 - W 0)) + ((k + 1 : ℕ) : ℝ) * Real.log 2) +
          ((1 - W 0) * (1 / 2) ^ (k + 1) - W (k + 1))) =
        (∑ k ∈ Finset.range n, W (k + 1)) * Real.log (1 / (1 - W 0)) +
        (∑ k ∈ Finset.range n, W (k + 1) * ((k + 1 : ℕ) : ℝ)) * Real.log 2 +
        (1 - W 0) * (∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ (k + 1)) -
        ∑ k ∈ Finset.range n, W (k + 1) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e, geom_half, hd] at hs
    have hp : 0 ≤ (1 - W 0) * (1 / 2) ^ n := by positivity
    linarith

lemma final_arith (S d I D : ℝ) (h : S ≤ d + I * Real.log 2 + D) (hd : d ≤ I)
    (hD : D ≤ 2 * (I * Real.log 2)) (hd0 : 0 ≤ d) : S / Real.log 2 ≤ 5 * I := by
  have hl : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl0 : 0 < Real.log 2 := by linarith
  rw [div_le_iff₀ hl0]
  nlinarith

lemma avg_half_sub {n : ℕ} (g h : (Fin n → Bool) → ℝ) :
    avg (fun y => (g y - h y) / 2) = (avg g - avg h) / 2 := by
  have e : (fun x => (g x - h x) / 2) =
      fun x => (1 / 2 : ℝ) * g x + (-1 / 2 : ℝ) * h x := by
    funext x; ring
  rw [e, avg_add, avg_const_mul, avg_const_mul]
  ring

lemma avg_neg {n : ℕ} (g : (Fin n → Bool) → ℝ) : avg (fun x => -g x) = -avg g := by
  have e : (fun x => -g x) = fun x => (-1 : ℝ) * g x := by funext x; ring
  rw [e, avg_const_mul]
  ring

lemma coef_neg {n : ℕ} (g : (Fin n → Bool) → ℝ) (s : Fin n → Bool) :
    coef (fun x => -g x) s = -coef g s := by
  unfold coef
  rw [← avg_neg]
  congr 1
  funext x
  ring

lemma infl_neg {n : ℕ} (g : (Fin n → Bool) → ℝ) : infl (fun x => -g x) = infl g := by
  unfold infl
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coef_neg, neg_sq]

lemma avg_le_one {n : ℕ} (g : (Fin n → Bool) → ℝ) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    avg g ≤ 1 := by
  have h := avg_mono g (fun _ => 1) (fun x => by
    rcases hg x with h | h
    · rw [h]
    · rw [h]; norm_num)
  rwa [avg_const] at h

/-- The edge-isoperimetric inequality, in Fourier form. -/
lemma iso : ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ), (∀ x, g x = 1 ∨ g x = -1) →
    2 * Real.negMulLog ((1 - avg g) / 2) ≤ infl g * Real.log 2 := by
  intro n
  induction n with
  | zero =>
    intro g hg
    have hi : infl g = 0 := by simp [infl, cnt]
    have ha : avg g = g default := by
      unfold avg
      rw [Fintype.sum_unique, pow_zero, div_one]
      exact congrArg g (Subsingleton.elim _ _)
    rw [hi, ha]
    rcases hg default with h | h <;> rw [h] <;> norm_num
  | succ n ih =>
    intro g hg
    have h0 := ih (fun y : Fin n → Bool => g (Fin.cons false y)) (fun y => hg _)
    have h1 := ih (fun y : Fin n → Bool => g (Fin.cons true y)) (fun y => hg _)
    have ha0 := avg_le_one (fun y : Fin n → Bool => g (Fin.cons false y)) (fun y => hg _)
    have ha1 := avg_le_one (fun y : Fin n → Bool => g (Fin.cons true y)) (fun y => hg _)
    have hq1 := avg_mono
      (fun y : Fin n → Bool => (g (Fin.cons false y) - g (Fin.cons true y)) / 2)
      (fun y : Fin n → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2)
      (fun y => by
        rcases hg (Fin.cons false y) with h | h <;> rcases hg (Fin.cons true y) with h' | h' <;>
          rw [h, h'] <;> norm_num)
    have hq2 := avg_mono
      (fun y : Fin n → Bool => (g (Fin.cons true y) - g (Fin.cons false y)) / 2)
      (fun y : Fin n → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2)
      (fun y => by
        rcases hg (Fin.cons false y) with h | h <;> rcases hg (Fin.cons true y) with h' | h' <;>
          rw [h, h'] <;> norm_num)
    rw [avg_half_sub] at hq1 hq2
    rw [infl_succ, avg_succ]
    have hk := key_ineq_abs ((1 - avg (fun y : Fin n → Bool => g (Fin.cons false y))) / 2)
      ((1 - avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2)
      (avg (fun y : Fin n → Bool => ((g (Fin.cons false y) - g (Fin.cons true y)) / 2) ^ 2))
      (by linarith) (by linarith) (by linarith) (by linarith)
    have e : (1 - (avg (fun y : Fin n → Bool => g (Fin.cons false y)) +
        avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2) / 2 =
        ((1 - avg (fun y : Fin n → Bool => g (Fin.cons false y))) / 2 +
          (1 - avg (fun y : Fin n → Bool => g (Fin.cons true y))) / 2) / 2 := by ring
    rw [e]
    linarith

/-- Indicator vector of a finite set of coordinates. -/
def ind {n : ℕ} : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun S i := decide (i ∈ S)
  invFun s := Finset.univ.filter (fun i => s i = true)
  left_inv S := by ext i; simp
  right_inv s := by funext i; simp

lemma chi_ind {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    chi (ind S) x = ∏ i ∈ S, sgn (x i) := by
  rw [← Fintype.prod_ite_mem]
  unfold chi
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [ind, h, sgn]

lemma fourier_eq {n : ℕ} (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)) :
    fourier f S = coef (fun x => sgn (f x)) (ind S) := by
  simp only [OMA.S_wpc_entropy_influence_conjecture.fourier, coef, avg, chi_ind]
  rw [one_div, inv_mul_eq_div]

lemma cnt_ind {n : ℕ} (S : Finset (Fin n)) : cnt (ind S) = (S.card : ℝ) := by
  simp [cnt, ind]

lemma totalInfluence_eq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    totalInfluence f = infl (fun x => sgn (f x)) := by
  unfold totalInfluence infl
  rw [← Equiv.sum_comp ind]
  exact Finset.sum_congr rfl fun S _ => by rw [fourier_eq, cnt_ind]

lemma parseval_bool {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  have h := parseval n (fun x => sgn (f x))
  rw [← Equiv.sum_comp ind] at h
  simp only [← fourier_eq] at h
  rw [h]
  have e : (fun x => sgn (f x) ^ 2) = fun _ => (1 : ℝ) := by
    funext x; cases f x <;> simp [sgn]
  rw [e, avg_const]

lemma fourier_empty {n : ℕ} (f : (Fin n → Bool) → Bool) :
    fourier f ∅ = avg (fun x => sgn (f x)) := by
  simp only [OMA.S_wpc_entropy_influence_conjecture.fourier, avg, Finset.prod_empty, mul_one]
  rw [one_div, inv_mul_eq_div]

lemma sgn_pm (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

theorem final (n : ℕ) (f : (Fin n → Bool) → Bool) :
    ∑ k ∈ Finset.range (n + 1),
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k), fourier f S ^ 2) *
        Real.logb 2 (1 / ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
          fourier f S ^ 2)
      ≤ 5 * totalInfluence f := by
  have key : ∀ W : ℕ → ℝ,
      (∀ k, W k = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
        fourier f S ^ 2) →
      ∑ k ∈ Finset.range (n + 1), W k * Real.logb 2 (1 / W k) ≤ 5 * totalInfluence f := by
    intro W hWdef
    have hW : ∀ k, 0 ≤ W k := fun k => by
      rw [hWdef]; exact Finset.sum_nonneg fun S _ => sq_nonneg _
    have hsum : ∑ k ∈ Finset.range (n + 1), W k = 1 := by
      have h := sum_levels (fun S : Finset (Fin n) => fourier f S ^ 2) (fun _ => (1 : ℝ))
      simp only [mul_one] at h
      rw [← parseval_bool f, ← h]
      exact Finset.sum_congr rfl fun k _ => hWdef k
    have hI : ∑ k ∈ Finset.range (n + 1), W k * (k : ℝ) = totalInfluence f := by
      have h := sum_levels (fun S : Finset (Fin n) => fourier f S ^ 2) (fun k => (k : ℝ))
      unfold totalInfluence
      rw [Finset.sum_congr rfl fun S _ => mul_comm ((S.card : ℝ)) (fourier f S ^ 2), ← h]
      exact Finset.sum_congr rfl fun k _ => by rw [hWdef k]
    have hW0 : W 0 = avg (fun x => sgn (f x)) ^ 2 := by
      rw [hWdef 0, ← fourier_empty]
      simp [Finset.card_eq_zero, Finset.filter_eq']
    have hm : avg (fun x => sgn (f x)) ^ 2 ≤ 1 := by
      rw [← hW0, ← hsum]
      exact Finset.single_le_sum (fun k _ => hW k) (Finset.mem_range.mpr (Nat.succ_pos n))
    have i1 := iso n (fun x => sgn (f x)) (fun x => sgn_pm (f x))
    have i2 := iso n (fun x => -sgn (f x)) (fun x => by
      rcases sgn_pm (f x) with h | h <;> rw [h] <;> norm_num)
    rw [avg_neg, infl_neg, sub_neg_eq_add] at i2
    rw [← totalInfluence_eq] at i1 i2
    have hD := delta_log_le' _ _ hm i1 i2
    rw [← hW0] at hD
    have hL := level_bound n W hW hsum
    have hP := poincare n W hW hsum
    rw [hI] at hL hP
    have hfin := final_arith _ _ _ _ hL hP hD (by linarith [hW0 ▸ hm])
    have e : ∑ k ∈ Finset.range (n + 1), W k * Real.logb 2 (1 / W k) =
        (∑ k ∈ Finset.range (n + 1), W k * Real.log (1 / W k)) / Real.log 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by rw [Real.logb, mul_div_assoc]
    rw [e]
    exact hfin
  exact key _ (fun k => rfl)

end OMA.FEIH1

theorem OMA.solution : OMA.R_wpc_entropy_influence_conjecture_R1.H1 :=
  ⟨5, fun n f => OMA.FEIH1.final n f⟩
