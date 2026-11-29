import OMAStatements.S_oeis_a092035

open Real Finset

namespace A092035aux

noncomputable def w (n : ℕ) : ℝ := 1 / (((n+1).factorial : ℝ) * (n.factorial : ℝ))

noncomputable def Bj (j n : ℕ) : ℝ :=
  2 * 4 ^ n * ((2*j).factorial : ℝ) * (n.factorial : ℝ) * ((n+j).factorial : ℝ) /
    ((j.factorial : ℝ) * ((2*n+2*j+1).factorial : ℝ))

lemma beta (n : ℕ) : ∀ j : ℕ, ∫ t in (-1:ℝ)..1, t^(2*j) * (1 - t^2)^n = Bj j n := by
  induction n with
  | zero =>
    intro j
    simp only [pow_zero, mul_one, integral_pow]
    unfold Bj
    have h1 : ((-1:ℝ))^(2*j+1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [h1]
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, mul_zero,
      Nat.factorial_succ, one_pow]
    push_cast
    field_simp
    ring
  | succ n ih =>
    intro j
    have e : ∀ t:ℝ, t^(2*j) * (1 - t^2)^(n+1)
        = t^(2*j) * (1-t^2)^n - t^(2*(j+1)) * (1-t^2)^n := by
      intro t; ring
    simp_rw [e]
    rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ih j, ih (j+1)]
    unfold Bj
    rw [show 2*n+2*(j+1)+1 = (2*n+2*j+1)+1+1 by ring,
      show 2*(n+1)+2*j+1 = (2*n+2*j+1)+1+1 by ring, show 2*(j+1) = 2*j+1+1 by ring,
      show n+(j+1) = (n+j)+1 by ring, show n+1+j = (n+j)+1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma hasSum_int {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (c : ℕ → ℝ)
    (hF : ∀ n, ContinuousOn (F n) (Set.Icc (-1) 1))
    (hb : ∀ n, ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖F n t‖ ≤ c n) (hc : Summable c)
    (hl : ∀ t ∈ Set.Icc (-1:ℝ) 1, HasSum (fun n => F n t) (f t)) :
    HasSum (fun n => ∫ t in (-1:ℝ)..1, F n t) (∫ t in (-1:ℝ)..1, f t) := by
  have hsub : Set.uIoc (-1:ℝ) 1 ⊆ Set.Icc (-1) 1 := by
    rw [Set.uIoc_of_le (by norm_num)]; exact Set.Ioc_subset_Icc_self
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ => c n) ?_ ?_ ?_ ?_ ?_
  · intro n
    exact ((hF n).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · intro n; exact Filter.Eventually.of_forall (fun t ht => hb n t (hsub ht))
  · exact Filter.Eventually.of_forall (fun t _ => hc)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun t ht => hl t (hsub ht))

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

lemma w_summable : Summable w := by
  refine Summable.of_nonneg_of_le w_nonneg (fun n => ?_) (Real.summable_pow_div_factorial 1)
  unfold w
  rw [one_pow]
  have h1 : (1:ℝ) ≤ ((n+1).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  apply one_div_le_one_div_of_le h2
  nlinarith

lemma u_bounds {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) : 0 ≤ 1 - t^2 ∧ 1 - t^2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := ht
  constructor <;> nlinarith

noncomputable def W (t : ℝ) : ℝ := ∑' n, w n * (1 - t^2)^n

lemma term_le {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) (n : ℕ) : ‖w n * (1 - t^2)^n‖ ≤ w n := by
  obtain ⟨h0, h1⟩ := u_bounds ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w_nonneg n) (pow_nonneg h0 n))]
  calc w n * (1 - t^2)^n ≤ w n * 1 := by
        apply mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) (w_nonneg n)
    _ = w n := mul_one _

lemma hasSum_W {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    HasSum (fun n => w n * (1 - t^2)^n) (W t) :=
  (Summable.of_norm_bounded w_summable (term_le ht)).hasSum

lemma W_cont : ContinuousOn W (Set.Icc (-1) 1) :=
  continuousOn_tsum (fun n => (by fun_prop : Continuous fun t:ℝ => w n * (1 - t^2)^n).continuousOn)
    w_summable (fun n t ht => term_le ht n)

lemma W_bound {t : ℝ} (ht : t ∈ Set.Icc (-1:ℝ) 1) : ‖W t‖ ≤ ∑' n, w n := by
  rw [Real.norm_eq_abs]
  have h := hasSum_W ht
  rw [abs_le]
  constructor
  · have := hasSum_le (fun n => (by
      have := term_le ht n
      rw [Real.norm_eq_abs, abs_le] at this
      exact this.1 : -w n ≤ w n * (1 - t^2)^n)) w_summable.hasSum.neg h
    linarith
  · exact hasSum_le (fun n => le_trans (le_abs_self _) (term_le ht n)) h w_summable.hasSum

/-- integral against W -/
lemma intW (p : ℝ → ℝ) (hp : Continuous p) (P : ℝ) (hP : ∀ t ∈ Set.Icc (-1:ℝ) 1, ‖p t‖ ≤ P) :
    HasSum (fun n => w n * ∫ t in (-1:ℝ)..1, p t * (1 - t^2)^n)
      (∫ t in (-1:ℝ)..1, p t * W t) := by
  have := hasSum_int (F := fun n t => p t * (w n * (1 - t^2)^n)) (f := fun t => p t * W t)
    (fun n => P * w n) (fun n => (by fun_prop : Continuous fun t:ℝ => p t * (w n * (1 - t^2)^n)).continuousOn)
    (fun n t ht => by
      rw [norm_mul]
      exact mul_le_mul (hP t ht) (term_le ht n) (norm_nonneg _) (le_trans (norm_nonneg _) (hP t ht)))
    (w_summable.mul_left P) (fun t ht => (hasSum_W ht).mul_left (p t))
  convert this using 1
  funext n
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext t; ring

lemma Kn (z : ℝ) (n : ℕ) :
    HasSum (fun j => (-1)^j * z^(2*j) / ((2*j).factorial : ℝ) * Bj j n)
      (∫ t in (-1:ℝ)..1, Real.cos (z * t) * (1 - t^2)^n) := by
  have := hasSum_int (F := fun j t => (-1)^j * (z*t)^(2*j) / ((2*j).factorial : ℝ) * (1 - t^2)^n)
    (f := fun t => Real.cos (z * t) * (1 - t^2)^n)
    (fun j => z^(2*j) / ((2*j).factorial : ℝ))
    (fun j => (by fun_prop : Continuous fun t:ℝ =>
        (-1)^j * (z*t)^(2*j) / ((2*j).factorial : ℝ) * (1 - t^2)^n).continuousOn)
    (fun j t ht => by
      obtain ⟨h0, h1⟩ := u_bounds ht
      have ht2 : t^2 ≤ 1 := by linarith
      have hf : (0:ℝ) < ((2*j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hz : 0 ≤ z^(2*j) := by rw [pow_mul]; positivity
      have htt : 0 ≤ t^(2*j) := by rw [pow_mul]; positivity
      have htt1 : t^(2*j) ≤ 1 := by rw [pow_mul]; exact pow_le_one₀ (by positivity) ht2
      have hu : (1 - t^2)^n ≤ 1 := pow_le_one₀ h0 h1
      rw [Real.norm_eq_abs, mul_pow, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (pow_nonneg h0 n), abs_of_nonneg (mul_nonneg hz htt),
        abs_of_pos hf]
      rw [div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ hf.le
      calc z^(2*j) * t^(2*j) * (1 - t^2)^n ≤ z^(2*j) * 1 * 1 := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left htt1 hz) hu (pow_nonneg h0 n)
            positivity
        _ = z^(2*j) := by ring)
    (by simpa [pow_mul] using (Real.hasSum_cosh z).summable)
    (fun t _ => (Real.hasSum_cos (z*t)).mul_right _)
  convert this using 1
  funext j
  rw [← beta n j, ← intervalIntegral.integral_const_mul]
  congr 1; funext t; ring

noncomputable def LL (z : ℝ) (p : ℕ × ℕ) : ℝ := (-1)^p.2 * z^(2*p.2) * 4^p.1 * ((p.2+p.1).factorial : ℝ) /
    ((p.2.factorial : ℝ) * (p.1.factorial : ℝ) * ((2*p.2+2*p.1).factorial : ℝ))

lemma core (z : ℝ) (hz : 4 ≤ z^2) :
    Real.cos (Real.sqrt (z^2 - 4)) = Real.cos z + ∫ t in (-1:ℝ)..1, Real.cos (z * t) * W t := by
  let L := LL z
  have hLdef : L = LL z := rfl
  -- summability
  have hLs : Summable L := by
    have hgs : Summable (fun p : ℕ × ℕ => 4^p.1/(p.1.factorial : ℝ) * ((z^2)^p.2/(p.2.factorial : ℝ))) :=
      Summable.mul_of_nonneg (f := fun n : ℕ => (4:ℝ)^n/(n.factorial : ℝ))
        (g := fun n : ℕ => (z^2)^n/(n.factorial : ℝ))
        (Real.summable_pow_div_factorial 4) (Real.summable_pow_div_factorial (z^2))
        (fun n => by simp only [Pi.zero_apply]; positivity) (fun n => by simp only [Pi.zero_apply]; positivity)
    refine Summable.of_norm_bounded hgs (fun p => ?_)
    obtain ⟨n, j⟩ := p
    simp only [hLdef]; unfold LL; dsimp only
    have hf1 : (0:ℝ) < ((j+n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf2 : ((j+n).factorial : ℝ) ≤ ((2*j+2*n).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have hj : (0:ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hn : (0:ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hz2 : 0 ≤ z^(2*j) := by rw [pow_mul]; positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hz2, abs_of_pos hf1, abs_of_pos (by positivity : (0:ℝ) < (j.factorial : ℝ) * (n.factorial : ℝ) * ((2*j+2*n).factorial : ℝ)),
      abs_of_pos (by positivity : (0:ℝ) < 4^n), ← pow_mul]
    rw [div_le_iff₀ (by positivity)]
    have : 4 ^ n / (n.factorial : ℝ) * (z ^ (2 * j) / (j.factorial : ℝ)) *
        ((j.factorial : ℝ) * (n.factorial : ℝ) * ((2*j+2*n).factorial : ℝ))
        = z^(2*j) * 4^n * ((2*j+2*n).factorial : ℝ) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left hf2 (by positivity)
  -- antidiagonal sums
  have hanti : ∀ N : ℕ, ∑ p ∈ antidiagonal N, L p = (-1)^N * (z^2 - 4)^N / ((2*N).factorial : ℝ) := by
    intro N
    rw [show z^2 - 4 = (-4) + z^2 by ring, (Commute.all (-4:ℝ) (z^2)).add_pow' N, Finset.mul_sum,
      Finset.sum_div]
    apply Finset.sum_congr rfl
    rintro ⟨a, b⟩ hab
    rw [HasAntidiagonal.mem_antidiagonal] at hab
    subst hab
    simp only [hLdef, nsmul_eq_mul]; unfold LL; dsimp only
    have hc : ((a+b).choose a : ℝ) * (a.factorial : ℝ) * (b.factorial : ℝ) = ((a+b).factorial : ℝ) := by
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
      simp only [Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    rw [show b + a = a + b by ring, show 2*b+2*a = 2*(a+b) by ring, ← hc]
    have hm : (-4:ℝ)^a = (-1)^a * 4^a := by rw [← mul_pow]; norm_num
    rw [hm, ← pow_mul, pow_add]
    have hsq : ((-1:ℝ)^a)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have ha : (0:ℝ) < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hb : (0:ℝ) < (b.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hf : (0:ℝ) < ((2*(a+b)).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    field_simp
    rw [hsq, mul_one]
  have hV : HasSum L (Real.cos (Real.sqrt (z^2 - 4))) := by
    have h1 := hLs.hasSum
    have h2 : HasSum (fun N => ∑ p ∈ antidiagonal N, L p) (∑' p, L p) := by
      have := (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff (f := L)).mpr h1
      exact this.sigma (fun N => Finset.hasSum (antidiagonal N) L)
    have h3 : HasSum (fun N => ∑ p ∈ antidiagonal N, L p) (Real.cos (Real.sqrt (z^2 - 4))) := by
      have := Real.hasSum_cos (Real.sqrt (z^2 - 4))
      convert this using 1
      funext N
      rw [hanti N, pow_mul, Real.sq_sqrt (by linarith)]
    rw [h2.unique h3] at h1
    exact h1
  -- fiberwise
  have hg := hV.prod_fiberwise (fun n => (hLs.prod_factor n).hasSum)
  rw [← hasSum_nat_add_iff' 1] at hg
  simp only [Finset.range_one, Finset.sum_singleton] at hg
  have hg0 : ∑' j, L (0, j) = Real.cos z := by
    rw [Real.cos_eq_tsum]
    congr 1; funext j
    simp only [hLdef]; unfold LL; dsimp only
    have : (0:ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    simp
    field_simp
  have hgs : ∀ n, ∑' j, L (n+1, j) = w n * ∫ t in (-1:ℝ)..1, Real.cos (z * t) * (1 - t^2)^n := by
    intro n
    have e : ∀ j, L (n+1, j) = w n * ((-1)^j * z^(2*j) / ((2*j).factorial : ℝ) * Bj j n) := by
      intro j
      simp only [hLdef]; unfold LL; dsimp only
      unfold w Bj
      rw [show 2*j+2*(n+1) = (2*n+2*j+1)+1 by ring, show j+(n+1) = (n+j)+1 by ring]
      simp only [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    simp_rw [e]
    exact ((Kn z n).mul_left (w n)).tsum_eq
  simp only [hgs, hg0] at hg
  have hW := intW (fun t => Real.cos (z * t)) (by fun_prop) 1 (fun t _ => by
    rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have := hg.unique hW
  linarith

lemma fourier_alt {θ : ℝ} (h1 : -π ≤ θ) (h2 : θ ≤ π) :
    HasSum (fun k : ℕ => (-1:ℝ)^k / (((k+1 : ℕ) : ℝ))^2 * Real.cos (((k+1 : ℕ) : ℝ) * θ))
      (π^2/12 - θ^2/4) := by
  have hpi := Real.pi_pos
  have hx : (θ + π) / (2*π) ∈ Set.Icc (0:ℝ) 1 := by
    constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]; linarith
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_mul,
    Real.cos_zero] at h
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval ((θ + π) / (2*π))
      = ((θ + π) / (2*π))^2 - (θ + π) / (2*π) + 1/6 := by
    simp [Polynomial.bernoulli, Finset.sum_range_succ]
    ring
  rw [hB] at h
  have h' := h.neg
  have e1 : (fun b : ℕ => -(1 / ((b+1:ℕ):ℝ)^(2*1) * Real.cos (2*π*((b+1:ℕ):ℝ)*((θ+π)/(2*π)))))
      = fun k : ℕ => (-1:ℝ)^k / ((k+1:ℕ):ℝ)^2 * Real.cos (((k+1:ℕ):ℝ)*θ) := by
    funext k
    have : 2 * π * ((k + 1 : ℕ) : ℝ) * ((θ + π) / (2 * π))
        = ((k+1 : ℕ) : ℝ) * θ + ((k+1 : ℕ) : ℝ) * π := by
      field_simp
    rw [this, Real.cos_add_nat_mul_pi, pow_succ]
    ring
  have e2 : -((-1:ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / ((2 * 1).factorial : ℝ) *
          (((θ + π) / (2 * π)) ^ 2 - (θ + π) / (2 * π) + 1 / 6) - 1 / 0 ^ (2 * 1) * 1)
      = π^2/12 - θ^2/4 := by
    norm_num [Nat.factorial]
    field_simp
    ring
  rw [e1, e2] at h'
  exact h'

lemma m0 : HasSum (fun n => w n * Bj 0 n) (Real.cosh 2 - 1) := by
  have h := Real.hasSum_cosh 2
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at h
  have e : (fun n : ℕ => (2:ℝ)^(2*(n+1)) / ((2*(n+1)).factorial : ℝ)) = fun n => w n * Bj 0 n := by
    funext n
    unfold w Bj
    rw [pow_mul, show 2*(n+1) = (2*n+1)+1 by ring, show 2*n+2*0+1 = 2*n+1 by ring,
      show n + 0 = n by ring]
    simp only [Nat.factorial_succ, mul_zero, Nat.factorial_zero]
    push_cast
    field_simp
    ring
  rw [e] at h
  exact h

lemma m1 : HasSum (fun n => w n * Bj 1 n) (Real.sinh 2 / 2 - 1) := by
  have h := Real.hasSum_sinh 2
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add, pow_one, Nat.factorial_one,
    Nat.cast_one, div_one] at h
  have h2 := h.div_const 2
  have e : (fun n : ℕ => (2:ℝ)^(2*(n+1)+1) / ((2*(n+1)+1).factorial : ℝ) / 2) = fun n => w n * Bj 1 n := by
    funext n
    unfold w Bj
    rw [pow_succ, pow_mul, show 2*(n+1)+1 = (2*n+1)+1+1 by ring, show 2*n+2*1+1 = (2*n+1)+1+1 by ring,
      show n + 1 = n + 1 by rfl]
    simp only [Nat.factorial_succ, Nat.factorial_zero, mul_one]
    push_cast
    field_simp
    ring
  rw [e] at h2
  have e3 : (Real.sinh 2 - 2) / 2 = Real.sinh 2 / 2 - 1 := by ring
  rw [e3] at h2
  exact h2

theorem main_stmt :
    (Real.pi / Real.exp 1) ^ 2 =
      12 * ∑' k : ℕ,
        ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / 3 - 4)) := by
  have hpi3 := Real.pi_gt_three
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Real.sqrt (2 * π^2/3) := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hσ2 : σ^2 = 2*π^2/3 := by rw [hσ]; exact Real.sq_sqrt (by positivity)
  have hσπ : σ ≤ π := by nlinarith
  have hz : ∀ k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) ^ 2 * π ^ 2 / 3 - 4 = (((k+1:ℕ):ℝ)*σ)^2 - 4 := by
    intro k; rw [mul_pow, hσ2]; ring
  have hz4 : ∀ k : ℕ, 4 ≤ (((k+1:ℕ):ℝ)*σ)^2 := by
    intro k; rw [mul_pow, hσ2]
    have : (1:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos k
    have hp2 : 9 < π^2 := by nlinarith
    have hk2 : 1 ≤ ((k+1:ℕ):ℝ)^2 := by nlinarith
    nlinarith
  have hterm : ∀ k : ℕ, ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * π ^ 2 / 3 - 4))
      = ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * Real.cos (((k+1:ℕ):ℝ)*σ) +
        ∫ t in (-1:ℝ)..1, ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (((k+1:ℕ):ℝ) * (σ * t)) * W t := by
    intro k
    rw [hz k, core _ (hz4 k), mul_add, ← intervalIntegral.integral_const_mul]
    congr 1; congr 1; funext t; rw [mul_assoc (((k+1:ℕ):ℝ)) σ t]; ring
  have hA := fourier_alt (θ := σ) (by linarith) hσπ
  have hsumm : Summable (fun k : ℕ => 1 / (((k+1:ℕ):ℝ))^2 * ∑' n, w n) :=
    ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_right _
  have hB := hasSum_int
    (F := fun k t => ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) * Real.cos (((k+1:ℕ):ℝ) * (σ * t)) * W t)
    (f := fun t => (π^2/12 - (σ*t)^2/4) * W t)
    (fun k => 1 / (((k+1:ℕ):ℝ))^2 * ∑' n, w n)
    (fun k => ((by fun_prop : Continuous fun t:ℝ => ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
        Real.cos (((k+1:ℕ):ℝ) * (σ * t)))).continuousOn.mul W_cont)
    (fun k t ht => by
      have ha : ‖(-1:ℝ)^k / ((k+1:ℕ):ℝ)^2‖ = 1/(((k+1:ℕ):ℝ))^2 := by
        rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow, Real.norm_eq_abs,
          abs_of_pos (by positivity)]
      rw [norm_mul, norm_mul, ha]
      have hc : ‖Real.cos (((k+1:ℕ):ℝ) * (σ * t))‖ ≤ 1 := by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      calc 1 / (((k+1:ℕ):ℝ))^2 * ‖Real.cos (((k+1:ℕ):ℝ) * (σ * t))‖ * ‖W t‖
          ≤ 1 / (((k+1:ℕ):ℝ))^2 * 1 * ∑' n, w n := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) (W_bound ht)
              (norm_nonneg _) (by positivity)
        _ = 1 / (((k+1:ℕ):ℝ))^2 * ∑' n, w n := by ring)
    hsumm
    (fun t ht => by
      have h1 : σ * t ≤ σ := by nlinarith [ht.2]
      have h2 : -σ ≤ σ * t := by nlinarith [ht.1]
      exact (fourier_alt (θ := σ*t) (by linarith) (by linarith)).mul_right (W t))
  have hC := intW (fun t => π^2/12 - (σ*t)^2/4) (by fun_prop) (π^2/12 + σ^2/4) (fun t ht => by
    rw [Real.norm_eq_abs, abs_le]
    have : t^2 ≤ 1 := by nlinarith [ht.1, ht.2]
    constructor <;> nlinarith [sq_nonneg (σ*t), mul_pow σ t 2, sq_nonneg σ])
  have hi : ∀ n, ∫ t in (-1:ℝ)..1, (π^2/12 - (σ*t)^2/4) * (1-t^2)^n
      = π^2/12 * Bj 0 n - σ^2/4 * Bj 1 n := by
    intro n
    rw [← beta n 0, ← beta n 1, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
    congr 1; funext t; ring
  simp only [hi] at hC
  have e : (fun n => w n * (π^2/12 * Bj 0 n - σ^2/4 * Bj 1 n))
      = fun n => π^2/12 * (w n * Bj 0 n) - σ^2/4 * (w n * Bj 1 n) := by
    funext n; ring
  rw [e] at hC
  have hpw := hC.unique ((m0.mul_left (π^2/12)).sub (m1.mul_left (σ^2/4)))
  have hsum : HasSum (fun k : ℕ => ((-1 : ℝ) ^ k / ((k + 1 : ℕ) : ℝ) ^ 2) *
          Real.cos (Real.sqrt (2 * ((k + 1 : ℕ) : ℝ) ^ 2 * π ^ 2 / 3 - 4)))
        ((π^2/12 - σ^2/4) + ∫ t in (-1:ℝ)..1, (π^2/12 - (σ*t)^2/4) * W t) := by
    simp_rw [hterm]
    exact hA.add hB
  rw [hsum.tsum_eq, hpw, hσ2]
  have hcs := Real.cosh_sub_sinh (2:ℝ)
  have he : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have hn : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  rw [he] at hn
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_pow]
  field_simp
  linear_combination (-12 * Real.exp 1 ^ 2) * hcs - 12 * hn

end A092035aux

open OMA.S_oeis_a092035 in
theorem OMA.solution : type_of% @OMA.S_oeis_a092035.main := by
  exact A092035aux.main_stmt
