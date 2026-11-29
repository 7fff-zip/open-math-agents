import OMAStatements.S_mo_247321

/-!
For the recursion in MathOverflow 247321, write each polynomial as
`X * g n`. Rolle's theorem propagates its real roots. Laguerre's
inequality for real-rooted polynomials then controls the two successive
derivatives near the rightmost root.
-/

namespace IncreasingDerivatives

open Polynomial Set

private noncomputable def g : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => -X * derivative ((1 - X) * g n)

private noncomputable def P (n : ℕ) : ℝ[X] := X * g n

private lemma P_zero : P 0 = X := by simp [P, g]

private lemma P_succ (n : ℕ) :
    P (n+1) = P n - derivative (P n) * X * (1 - X) := by
  simp only [P, g, derivative_mul, derivative_sub, derivative_one, derivative_X]
  ring

private lemma next_eval (n : ℕ) (x : ℝ) :
    (P (n+1)).eval x = (P n).eval x - x*(1-x)*(P n).derivative.eval x := by
  rw [P_succ]
  simp
  ring

private lemma next_deriv (n : ℕ) (x : ℝ) :
    (P (n+1)).derivative.eval x =
      2*x*(P n).derivative.eval x - x*(1-x)*(P n).derivative.derivative.eval x := by
  rw [P_succ]
  simp [derivative_mul]
  ring

private lemma at_one (n : ℕ) : (P n).eval 1 = 1 := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih => simp [next_eval, ih]

private lemma deriv_one (n : ℕ) : 0 < (P n).derivative.eval 1 := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih => rw [next_deriv]; simpa using (mul_pos (by norm_num : (0:ℝ)<2) ih)

private lemma deriv_splits {p : ℝ[X]} (h : p.Splits) : p.derivative.Splits := by
  apply splits_iff_card_roots.mpr
  have ha := p.card_roots_le_derivative
  have hb := p.derivative.card_roots'
  have hc := splits_iff_card_roots.mp h
  rw [natDegree_derivative] at hb ⊢
  omega

private lemma real_roots (n : ℕ) : (P n).Splits := by
  have hg (i : ℕ) : (g i).Splits := by
    induction i with
    | zero => simp [g]
    | succ i ih =>
      have hl : (1 - X : ℝ[X]).Splits := by
        have h := (Splits.X_sub_C (1 : ℝ)).neg
        simpa using h
      exact Splits.X.neg.mul (deriv_splits (hl.mul ih))
  exact Splits.X.mul (hg n)

private lemma later_root (n : ℕ) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hr : (P n).IsRoot a) :
    ∃ b : ℝ, a < b ∧ b < 1 ∧ (P (n+1)).IsRoot b := by
  let q : ℝ[X] := (1-X) * g n
  have hga : (g n).eval a = 0 := by
    simpa [Polynomial.IsRoot, P, ha.ne'] using hr
  have hends : q.eval a = q.eval 1 := by simp [q, hga]
  obtain ⟨b, hb, hd⟩ := exists_deriv_eq_zero ha1 q.continuousOn hends
  have he : q.derivative.eval b = 0 := by simpa [q.deriv] using hd
  refine ⟨b, hb.1, hb.2, ?_⟩
  change (X * (-X * q.derivative) : ℝ[X]).eval b = 0
  simp only [eval_mul, eval_neg, eval_X, he, mul_zero]

private lemma root_past_three_quarters (j : ℕ) :
    ∃ y : ℝ, 3/4 < y ∧ y < 1 ∧ (P (j+3)).IsRoot y := by
  induction j with
  | zero =>
    have hneg : (P 3).eval (3/4:ℝ) < 0 := by norm_num [P, g, derivative_mul]
    obtain ⟨y,hy,hr⟩ := intermediate_value_Icc (by norm_num : (3/4:ℝ) ≤ 1)
      (P 3).continuousOn (show (0:ℝ) ∈ Icc ((P 3).eval (3/4)) ((P 3).eval 1)
        from ⟨hneg.le, by rw [at_one]; norm_num⟩)
    refine ⟨y, lt_of_le_of_ne hy.1 ?_, lt_of_le_of_ne hy.2 ?_, hr⟩
    · rintro rfl; linarith
    · rintro rfl; change (P 3).eval 1 = 0 at hr; rw [at_one] at hr; norm_num at hr
  | succ j ih =>
    obtain ⟨a,ha,ha1,hr⟩ := ih
    obtain ⟨b,hab,hb1,hb⟩ := later_root (j+3) (by linarith) ha1 hr
    exact ⟨b, ha.trans hab, hb1, hb⟩

private lemma laguerre {p : ℝ[X]} (hp : p.Splits) (x : ℝ) :
    p.eval x * p.derivative.derivative.eval x ≤ (p.derivative.eval x)^2 := by
  induction hp using Submonoid.closure_induction with
  | mem p hp =>
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp [derivative_add]
  | one => simp
  | mul p q _ _ ihp ihq =>
    have ha := mul_nonneg (sq_nonneg (q.eval x)) (sub_nonneg.mpr ihp)
    have hb := mul_nonneg (sq_nonneg (p.eval x)) (sub_nonneg.mpr ihq)
    simp only [derivative_mul, map_add, eval_mul, eval_add]
    nlinarith only [ha, hb]

private lemma deriv_pos_of_pos {p : ℝ[X]} (hs : p.Splits) {x : ℝ} (hx : x ≤ 1)
    (hp : ∀ t ∈ Icc x 1, 0 < p.eval t) (h1 : 0 < p.derivative.eval 1) :
    0 < p.derivative.eval x := by
  let d : ℝ → ℝ := fun t => p.derivative.eval t / p.eval t
  have hdiff (t : ℝ) (ht : t ∈ Icc x 1) :
      HasDerivAt d ((p.derivative.derivative.eval t * p.eval t -
        p.derivative.eval t * p.derivative.eval t) / p.eval t ^ 2) t :=
    (p.derivative.hasDerivAt t).div (p.hasDerivAt t) (hp t ht).ne'
  have hanti : AntitoneOn d (Icc x 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x 1)
      (fun t ht => (hdiff t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hdiff t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    nlinarith only [laguerre hs t]
  have hdx := hanti (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hd1 : 0 < d 1 := div_pos h1 (hp 1 (right_mem_Icc.mpr hx))
  exact (div_pos_iff_of_pos_right (hp x (left_mem_Icc.mpr hx))).mp (hd1.trans_le hdx)

private lemma eval_nonneg {p : ℝ[X]} {x : ℝ} (hx : x < 1) (h1 : 0 < p.eval 1)
    (h : ∀ y : ℝ, x < y → y < 1 → ¬p.IsRoot y) : 0 ≤ p.eval x := by
  by_contra! hneg
  obtain ⟨y,hy,hr⟩ := intermediate_value_Icc hx.le p.continuousOn
    (show (0:ℝ) ∈ Icc (p.eval x) (p.eval 1) from ⟨hneg.le, h1.le⟩)
  have hxy : x < y := lt_of_le_of_ne hy.1 (by rintro rfl; linarith)
  have hy1 : y < 1 := lt_of_le_of_ne hy.2 (by rintro rfl; linarith)
  exact h y hxy hy1 hr

private lemma eval_pos_tail {p : ℝ[X]} {x : ℝ} (h1 : 0 < p.eval 1)
    (h : ∀ y : ℝ, x ≤ y → y < 1 → ¬p.IsRoot y) :
    ∀ y ∈ Icc x 1, 0 < p.eval y := by
  intro y hy
  rcases lt_or_eq_of_le hy.2 with hy1 | rfl
  · have hn := eval_nonneg hy1 h1 (fun z hz hz1 => h z (hy.1.trans hz.le) hz1)
    exact lt_of_le_of_ne hn (Ne.symm (h y hy.1 hy1))
  · exact h1

private lemma prev_clear (n : ℕ) {x : ℝ} (hx : 0 < x)
    (h : ∀ y : ℝ, x < y → y < 1 → ¬ (P (n+1)).IsRoot y) :
    ∀ y : ℝ, x ≤ y → y < 1 → ¬ (P n).IsRoot y := by
  intro y hxy hy1 hr
  obtain ⟨b, hb, hb1, hbr⟩ := later_root n (hx.trans_le hxy) hy1 hr
  exact h b (hxy.trans_lt hb) hb1 hbr

private lemma derivative_comparison {x h p d d₂ b e : ℝ}
    (hx : (3/4:ℝ) < x) (hh : 0 < h) (hp : 0 < p) (hd : 0 < d)
    (hf : 0 < p-h*d) (he : 0 ≤ e)
    (hb : b = 2*x*d-h*d₂) (heq : e = p-h*d-h*b) (hl : p*d₂ ≤ d^2) :
    d < b := by
  let A := h*d
  have hA : 0 < A := mul_pos hh hd
  have hAp : A < p := by dsimp [A]; linarith
  have bound : p*e ≤ p^2-(1+2*x)*p*A+A^2 := by
    rw [heq, hb]
    dsimp [A]
    nlinarith only [mul_nonneg (sq_nonneg h) (sub_nonneg.mpr hl)]
  have hhalf : A < p/2 := by
    by_contra! hc
    have h1 := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hAp.le)
    have h2 := mul_pos (show 0 < 2*x-3/2 by linarith) (mul_pos hp hA)
    have h3 := mul_nonneg hp.le (sub_nonneg.mpr hc)
    nlinarith only [h1,h2,h3,bound,mul_nonneg hp.le he]
  have hc : 0 < (2*x-1)*p - A := by
    nlinarith only [mul_pos (show 0 < 2*x-3/2 by linarith) hp, hhalf]
  have ht := mul_pos hc hd
  dsimp [A] at ht
  have hv : 0 < p*(b-d) := by
    rw [hb]
    nlinarith only [ht, mul_nonneg hh.le (sub_nonneg.mpr hl)]
  exact sub_pos.mp ((mul_pos_iff_of_pos_left hp).mp hv)

private lemma claim (k : ℕ) (x : ℝ) (hx1 : x < 1)
    (hx : ∀ y : ℝ, (P (k+3)).IsRoot y → y ≤ x) :
    (P (k+1)).derivative.eval x < (P (k+2)).derivative.eval x := by
  obtain ⟨z,hz,_,hzr⟩ := root_past_three_quarters k
  have hxq := hz.trans_le (hx z hzr)
  have hx0 : 0 < x := by linarith
  have hlast : ∀ y : ℝ, x < y → y < 1 → ¬(P (k+3)).IsRoot y :=
    fun y hy _ hr => (hx y hr).not_gt hy
  have hmiddle := prev_clear (k+2) hx0 hlast
  have hfirst := prev_clear (k+1) hx0 (fun y hy => hmiddle y hy.le)
  have pone (i : ℕ) : 0 < (P i).eval 1 := by rw [at_one]; norm_num
  have hp := eval_pos_tail (pone (k+1)) hfirst
  have hc := eval_pos_tail (pone (k+2)) hmiddle x (left_mem_Icc.mpr hx1.le)
  rw [next_eval] at hc
  have hd := deriv_pos_of_pos (real_roots (k+1)) hx1.le hp (deriv_one (k+1))
  apply derivative_comparison hxq (mul_pos hx0 (by linarith : 0 < 1-x))
    (hp x (left_mem_Icc.mpr hx1.le)) hd hc (eval_nonneg hx1 (pone (k+3)) hlast)
    (next_deriv (k+1) x)
  · rw [next_eval (k+2), next_eval (k+1)]
  · exact laguerre (real_roots (k+1)) x

end IncreasingDerivatives

theorem OMA.solution : type_of% @OMA.S_mo_247321.main := by
  intro f h0 hrec n hn x hx1 hx
  have heq (i : ℕ) : f i = IncreasingDerivatives.P i := by
    induction i with
    | zero => rw [h0, IncreasingDerivatives.P_zero]
    | succ i ih => rw [hrec, IncreasingDerivatives.P_succ, ih]
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  simp only [heq] at hx ⊢
  exact IncreasingDerivatives.claim k x hx1 hx

