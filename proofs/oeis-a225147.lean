import OMAStatements.S_oeis_a225147

/-!
# OEIS A225147: Gladkovskii's continued fraction for `Im((1-I)^(1-n) A_{n,3}(I))`

Parts 1, 3 and 4 below (formal inverses, the series `exp(-2t) sinh(3t)^k sech(3t)^(k+1)`, their
normalized Laplace transforms `Uhat k`, the three-term relation between them and the exact tails
of the continued fraction) are adapted, with the constants 3, 4, 16 changed to 2, 3, 9, from the
merged proof of oeis-a156201 by GitHub user Volkopat. They give
`[x^n] gladGF N = -(n! [t^n] exp(-2t) sech(3t))` for `n ≤ 2N`.

Parts 5 to 7 are new. With `c n m = B(n+1, m+1/3, 3)` the coefficients of `A_{n,3}`:
* `Sum_m c n m x^m = (1-x)^(n+1) Sum_j (3j+1)^n x^j` as power series (from the recurrence of `B`);
* hence `A_n(x) = (1-x)^(n+1) + x Sum_k C(n,k) 3^(n-k) (1-x)^(n-k) A_k(x)` as polynomials;
* evaluating at `x = I` and comparing with the same recurrence for
  `(1-I)^(n+1) (s n + I s' n)/2`, where `s n = n! [t^n] exp(-2t) sech(3t)` and
  `s' n = n! [t^n] exp(t) sech(3t)`, gives `A_n(I)` in closed form and `a n = -s n`.
-/

namespace OMA.A225147Proof

open OMA.S_oeis_a225147 Finset

/-! ## Parts 1, 3, 4: J-fraction machinery

Adapted (constants changed from 3, 4, 16 to 2, 3, 9) from the merged proof of oeis-a156201 by
GitHub user Volkopat. -/

/-! ### Part 1: Formal power series inverse lemmas -/

theorem coeff_mul_eq_sum_range (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

theorem coeff_X_mul_zero (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (PowerSeries.X * f) = 0 := by
  rw [coeff_mul_eq_sum_range]; simp

theorem coeff_X_mul_succ (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (PowerSeries.X * f) = PowerSeries.coeff n f := by
  rw [coeff_mul_eq_sum_range, Finset.sum_eq_single 1]
  · simp
  · intro b _ hb; rw [PowerSeries.coeff_X, if_neg hb, zero_mul]
  · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

theorem coeff_invOneSub (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (invOneSub f) = invOneSubAux f n := by
  unfold invOneSub; simp

theorem one_sub_X_mul_invOneSub (f : PowerSeries ℚ) :
    (1 - PowerSeries.X * f) * invOneSub f = 1 := by
  apply PowerSeries.ext; intro n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [mul_assoc, coeff_X_mul_zero, PowerSeries.coeff_one, if_pos rfl, coeff_invOneSub]
    simp [invOneSubAux]
  | succ m =>
    rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), coeff_invOneSub, invOneSubAux,
      mul_assoc, coeff_X_mul_succ, coeff_mul_eq_sum_range]
    have hsum : ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * PowerSeries.coeff (m - i) (invOneSub f) =
        ∑ i ∈ Finset.range (m + 1),
          PowerSeries.coeff i f * invOneSubAux f (m - i) :=
      Finset.sum_congr rfl (fun i _ => by rw [coeff_invOneSub])
    rw [hsum, sub_self]

theorem mul_invUnit1 (f : PowerSeries ℚ) (hc0 : PowerSeries.coeff 0 f = 1) :
    f * invUnit1 f = 1 := by
  have h1 : 1 - PowerSeries.X * PowerSeries.mk (fun n => -PowerSeries.coeff (n + 1) f) = f := by
    apply PowerSeries.ext; intro n
    rw [map_sub]
    cases n with
    | zero => rw [PowerSeries.coeff_one, if_pos rfl, coeff_X_mul_zero, sub_zero, hc0]
    | succ m =>
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero m), coeff_X_mul_succ,
        PowerSeries.coeff_mk, zero_sub, neg_neg]
  unfold invUnit1
  conv_lhs => arg 1; rw [← h1]
  exact one_sub_X_mul_invOneSub _

theorem coeff_zero_invUnit1 (f : PowerSeries ℚ) :
    PowerSeries.coeff 0 (invUnit1 f) = 1 := by
  unfold invUnit1; rw [coeff_invOneSub]; simp [invOneSubAux]

theorem invUnit1_unique (f g : PowerSeries ℚ) (hc0 : PowerSeries.coeff 0 f = 1)
    (h : f * g = 1) : g = invUnit1 f := by
  have h1 := mul_invUnit1 f hc0
  calc
    g = 1 * g := (one_mul g).symm
    _ = (f * invUnit1 f) * g := by rw [h1]
    _ = invUnit1 f * (f * g) := by ring
    _ = invUnit1 f * 1 := by rw [h]
    _ = invUnit1 f := mul_one _

theorem invOneSub_congr_lt (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ i < m, PowerSeries.coeff i f = PowerSeries.coeff i g) :
    ∀ n ≤ m, PowerSeries.coeff n (invOneSub f) = PowerSeries.coeff n (invOneSub g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnm
    rw [coeff_invOneSub, coeff_invOneSub]
    cases n with
    | zero => simp [invOneSubAux]
    | succ k =>
      simp only [invOneSubAux]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hilt : i < k + 1 := Finset.mem_range.mp hi
      rw [h i (by omega)]
      congr 1
      rw [← coeff_invOneSub, ← coeff_invOneSub]
      exact ih (k - i) (by omega) (by omega)

theorem invUnit1_congr (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ n ≤ m, PowerSeries.coeff n f = PowerSeries.coeff n g) :
    ∀ n ≤ m, PowerSeries.coeff n (invUnit1 f) = PowerSeries.coeff n (invUnit1 g) := by
  unfold invUnit1
  refine invOneSub_congr_lt _ _ m (fun i hi => ?_)
  simp only [PowerSeries.coeff_mk]
  rw [h (i + 1) (by omega)]

theorem mul_congr_le (f₁ f₂ g₁ g₂ : PowerSeries ℚ) (m : ℕ)
    (hf : ∀ n ≤ m, PowerSeries.coeff n f₁ = PowerSeries.coeff n f₂)
    (hg : ∀ n ≤ m, PowerSeries.coeff n g₁ = PowerSeries.coeff n g₂) :
    ∀ n ≤ m, PowerSeries.coeff n (f₁ * g₁) = PowerSeries.coeff n (f₂ * g₂) := by
  intro n hn
  rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hilt : i < n + 1 := Finset.mem_range.mp hi
  rw [hf i (by omega), hg (n - i) (by omega)]

theorem X_sq_mul_congr (f g : PowerSeries ℚ) (m : ℕ)
    (h : ∀ n ≤ m, PowerSeries.coeff n f = PowerSeries.coeff n g) :
    ∀ n ≤ m + 2, PowerSeries.coeff n (PowerSeries.X ^ 2 * f) =
      PowerSeries.coeff n (PowerSeries.X ^ 2 * g) := by
  intro n hn
  have hsq : PowerSeries.X ^ 2 = (PowerSeries.X : PowerSeries ℚ) * PowerSeries.X := sq _
  rw [hsq, mul_assoc, mul_assoc]
  cases n with
  | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero]
  | succ n1 =>
    rw [coeff_X_mul_succ, coeff_X_mul_succ]
    cases n1 with
    | zero => rw [coeff_X_mul_zero, coeff_X_mul_zero]
    | succ n2 =>
      rw [coeff_X_mul_succ, coeff_X_mul_succ]
      exact h n2 (by omega)

theorem gladStep_congr (k : ℕ) (t₁ t₂ : PowerSeries ℚ) (m : ℕ)
    (ht : ∀ n ≤ m, PowerSeries.coeff n t₁ = PowerSeries.coeff n t₂) :
    ∀ n ≤ m + 2, PowerSeries.coeff n (gladStep k t₁) = PowerSeries.coeff n (gladStep k t₂) := by
  intro n hn
  unfold gladStep
  dsimp only
  rw [map_sub, map_sub]
  congr 1
  have hinv_t : ∀ i ≤ m, PowerSeries.coeff i (invUnit1 t₁) = PowerSeries.coeff i (invUnit1 t₂) :=
    invUnit1_congr t₁ t₂ m ht
  have hden : ∀ i ≤ m, PowerSeries.coeff i
        (PowerSeries.C ((9 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 +
          (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 t₁) =
      PowerSeries.coeff i
        (PowerSeries.C ((9 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 +
          (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 t₂) := by
    intro i hi
    rw [map_add, map_add]
    congr 1
    exact mul_congr_le _ _ _ _ m (fun _ _ => rfl) hinv_t i hi
  have hinv_den := invUnit1_congr _ _ m hden
  rw [mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  congr 1
  exact X_sq_mul_congr _ _ m hinv_den n hn

theorem gladFold_congr (k d : ℕ) (t₁ t₂ : PowerSeries ℚ)
    (hc0 : PowerSeries.coeff 0 t₁ = PowerSeries.coeff 0 t₂) :
    ∀ n ≤ 2 * d, PowerSeries.coeff n (gladFold k d t₁) = PowerSeries.coeff n (gladFold k d t₂) := by
  induction d generalizing k with
  | zero =>
    intro n hn
    have : n = 0 := by omega
    subst this
    simpa [gladFold] using hc0
  | succ d ih =>
    intro n hn
    simp only [gladFold]
    exact gladStep_congr k _ _ (2 * d) (ih (k + 1)) n (by omega)

/-! ### Part 3: Formal exponential/hyperbolic series and Laplace transform ODE -/

noncomputable def expPS (r : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => r ^ n / (n.factorial : ℚ))

theorem coeff_expPS (r : ℚ) (n : ℕ) :
    PowerSeries.coeff n (expPS r) = r ^ n / (n.factorial : ℚ) := by
  unfold expPS; simp

theorem expPS_zero : expPS 0 = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_expPS]
  | succ m => simp [coeff_expPS]

theorem expPS_mul (r s : ℚ) : expPS r * expPS s = expPS (r + s) := by
  ext n
  rw [coeff_mul_eq_sum_range, coeff_expPS]
  simp_rw [coeff_expPS]
  have hbin : (r + s) ^ n = ∑ i ∈ Finset.range (n + 1), r ^ i * s ^ (n - i) * (Nat.choose n i : ℚ) :=
    add_pow r s n
  rw [hbin, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (Nat.choose n i : ℚ) * (i.factorial : ℚ) * ((n - i).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hile
  have hne1 : (i.factorial : ℚ) ≠ 0 := by positivity
  have hne2 : ((n - i).factorial : ℚ) ≠ 0 := by positivity
  have hne3 : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]
  rw [← hch]; ring

/-- Formal derivative on `PowerSeries ℚ`. -/
noncomputable def derivPS (f : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => ((n + 1 : ℕ) : ℚ) * PowerSeries.coeff (n + 1) f)

theorem derivPS_add (f g : PowerSeries ℚ) :
    derivPS (f + g) = derivPS f + derivPS g := by
  ext n; simp [derivPS]; ring

theorem derivPS_sub (f g : PowerSeries ℚ) :
    derivPS (f - g) = derivPS f - derivPS g := by
  ext n; simp [derivPS]; ring

theorem derivPS_C_mul (a : ℚ) (f : PowerSeries ℚ) :
    derivPS (PowerSeries.C a * f) = PowerSeries.C a * derivPS f := by
  ext n; simp [derivPS]; ring

theorem derivPS_mul (f g : PowerSeries ℚ) :
    derivPS (f * g) = derivPS f * g + f * derivPS g := by
  ext n
  simp only [derivPS, PowerSeries.coeff_mk, map_add]
  rw [coeff_mul_eq_sum_range, coeff_mul_eq_sum_range, coeff_mul_eq_sum_range]
  simp only [PowerSeries.coeff_mk]
  have hsum : ((n + 1 : ℕ) : ℚ) *
        ∑ i ∈ Finset.range (n + 2), PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g =
      (∑ i ∈ Finset.range (n + 2),
        ((i : ℚ) * PowerSeries.coeff i f) * PowerSeries.coeff (n + 1 - i) g) +
      (∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * (((n + 1 - i : ℕ) : ℚ) * PowerSeries.coeff (n + 1 - i) g)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hadd : (i : ℚ) + ((n + 1 - i : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : i + (n + 1 - i) = n + 1)
    linear_combination -(PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) * hadd
  rw [hsum]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hidx : n + 1 - (i + 1) = n - i := by omega
    rw [hidx]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hidx : n + 1 - i = (n - i) + 1 := by omega
    rw [hidx]

theorem derivPS_pow (f : PowerSeries ℚ) (k : ℕ) :
    derivPS (f ^ k) = PowerSeries.C (k : ℚ) * f ^ (k - 1) * derivPS f := by
  induction k with
  | zero =>
    ext n; simp [derivPS, PowerSeries.coeff_one]
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [pow_succ, derivPS_mul, ih]
      simp only [Nat.add_sub_cancel]
      have hpow : f ^ k' * f = f ^ (k' + 1) := (pow_succ f k').symm
      have hcast : PowerSeries.C ((k' + 2 : ℕ) : ℚ) =
          PowerSeries.C ((k' + 1 : ℕ) : ℚ) + 1 := by
        simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]; ring
      rw [hcast]
      linear_combination PowerSeries.C ((k' + 1 : ℕ) : ℚ) * derivPS f * hpow

theorem derivPS_expPS (r : ℚ) : derivPS (expPS r) = PowerSeries.C r * expPS r := by
  ext n
  simp only [derivPS, coeff_expPS, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    pow_succ, Nat.factorial_succ]
  have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hne2 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

noncomputable def coshM : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (expPS 3 + expPS (-3))

noncomputable def sinhM : PowerSeries ℚ :=
  PowerSeries.C (1 / 2 : ℚ) * (expPS 3 - expPS (-3))

noncomputable def sechM : PowerSeries ℚ :=
  invUnit1 coshM

theorem coeff_zero_coshM : PowerSeries.coeff 0 coshM = 1 := by
  simp only [coshM, PowerSeries.coeff_C_mul, map_add, coeff_expPS]; norm_num

theorem coeff_zero_sinhM : PowerSeries.coeff 0 sinhM = 0 := by
  simp only [sinhM, PowerSeries.coeff_C_mul, map_sub, coeff_expPS]; norm_num

theorem coeff_one_sinhM : PowerSeries.coeff 1 sinhM = 3 := by
  simp [sinhM, coeff_expPS]; norm_num

theorem coshM_mul_sechM : coshM * sechM = 1 :=
  mul_invUnit1 coshM coeff_zero_coshM

theorem coshM_sq_sub_sinhM_sq : coshM ^ 2 - sinhM ^ 2 = 1 := by
  unfold coshM sinhM
  have h1 : expPS (3 : ℚ) * expPS (-3 : ℚ) = 1 := by
    rw [expPS_mul]; simp [expPS_zero]
  have h2 : (PowerSeries.C (1 / 2 : ℚ) * (expPS 3 + expPS (-3))) ^ 2 -
      (PowerSeries.C (1 / 2 : ℚ) * (expPS 3 - expPS (-3))) ^ 2 =
      PowerSeries.C (1 : ℚ) * (expPS 3 * expPS (-3)) := by
    have hc : PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C (1 / 2 : ℚ) * 4 = PowerSeries.C 1 := by
      rw [show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl, ← map_mul, ← map_mul]; norm_num
    linear_combination (expPS 3 * expPS (-3)) * hc
  rw [h2, h1, map_one, one_mul]

theorem derivPS_coshM : derivPS coshM = PowerSeries.C (3 : ℚ) * sinhM := by
  unfold coshM sinhM
  rw [derivPS_C_mul, derivPS_add, derivPS_expPS, derivPS_expPS]
  rw [map_neg]
  ring

theorem derivPS_sinhM : derivPS sinhM = PowerSeries.C (3 : ℚ) * coshM := by
  unfold coshM sinhM
  rw [derivPS_C_mul, derivPS_sub, derivPS_expPS, derivPS_expPS]
  rw [map_neg]
  ring

theorem derivPS_sechM : derivPS sechM = -PowerSeries.C (3 : ℚ) * sinhM * sechM ^ 2 := by
  have h0 : derivPS (coshM * sechM) = 0 := by
    rw [coshM_mul_sechM]
    ext n; simp [derivPS, PowerSeries.coeff_one]
  rw [derivPS_mul, derivPS_coshM] at h0
  calc
    derivPS sechM = 1 * derivPS sechM := (one_mul _).symm
    _ = (coshM * sechM) * derivPS sechM := by rw [coshM_mul_sechM]
    _ = sechM * (coshM * derivPS sechM) := by ring
    _ = sechM * (-(PowerSeries.C (3 : ℚ) * sinhM * sechM)) := by
        have : coshM * derivPS sechM = -(PowerSeries.C (3 : ℚ) * sinhM * sechM) := by
          linear_combination h0
        rw [this]
    _ = -PowerSeries.C (3 : ℚ) * sinhM * sechM ^ 2 := by ring

/-- Auxiliary E.G.F. `uPS k = exp(-2 * t) * sinh(3 * t)^k * sech(3 * t)^(k + 1)`. -/
noncomputable def uPS (k : ℕ) : PowerSeries ℚ :=
  expPS (-2) * sinhM ^ k * sechM ^ (k + 1)

theorem derivPS_uPS (k : ℕ) :
    derivPS (uPS k) =
      (if k = 0 then 0 else PowerSeries.C (((k * 3 : ℕ) : ℚ)) * uPS (k - 1)) -
        PowerSeries.C (2 : ℚ) * uPS k -
        PowerSeries.C ((((k + 1) * 3 : ℕ) : ℚ)) * uPS (k + 1) := by
  unfold uPS
  rw [derivPS_mul, derivPS_mul, derivPS_expPS, derivPS_pow, derivPS_pow, derivPS_sinhM, derivPS_sechM]
  simp only [Nat.add_sub_cancel]
  have hcs : coshM * sechM = 1 := coshM_mul_sechM
  cases k with
  | zero =>
    simp only [ite_true, pow_zero, Nat.cast_zero, map_zero, zero_mul, mul_one, one_mul,
      pow_one, zero_sub, Nat.zero_add, Nat.cast_one, map_one]
    rw [map_neg]
    ring
  | succ k' =>
    rw [if_neg (by omega : k' + 1 ≠ 0), Nat.add_sub_cancel]
    have hmid : expPS (-2) * (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * sinhM ^ k' *
          (PowerSeries.C (3 : ℚ) * coshM)) * sechM ^ (k' + 2) =
        PowerSeries.C ((((k' + 1) * 3 : ℕ) : ℚ)) * (expPS (-2) * sinhM ^ k' * sechM ^ (k' + 1)) := by
      have hpow : coshM * sechM ^ (k' + 2) = sechM ^ (k' + 1) := by
        rw [pow_succ', ← mul_assoc, hcs, one_mul]
      have hcm : PowerSeries.C ((k' + 1 : ℕ) : ℚ) * PowerSeries.C (3 : ℚ) =
          PowerSeries.C ((((k' + 1) * 3 : ℕ) : ℚ)) := by
        rw [← map_mul]; push_cast; rfl
      calc
        expPS (-2) * (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * sinhM ^ k' *
            (PowerSeries.C (3 : ℚ) * coshM)) * sechM ^ (k' + 2)
          = (PowerSeries.C ((k' + 1 : ℕ) : ℚ) * PowerSeries.C (3 : ℚ)) *
              (expPS (-2) * sinhM ^ k' * (coshM * sechM ^ (k' + 2))) := by ring
        _ = PowerSeries.C ((((k' + 1) * 3 : ℕ) : ℚ)) *
              (expPS (-2) * sinhM ^ k' * sechM ^ (k' + 1)) := by rw [hcm, hpow]
    have hlast : expPS (-2) * sinhM ^ (k' + 1) *
          (PowerSeries.C ((k' + 2 : ℕ) : ℚ) * sechM ^ (k' + 1) *
            (-PowerSeries.C (3 : ℚ) * sinhM * sechM ^ 2)) =
        -PowerSeries.C ((((k' + 2) * 3 : ℕ) : ℚ)) *
          (expPS (-2) * sinhM ^ (k' + 2) * sechM ^ (k' + 3)) := by
      have hcm : PowerSeries.C ((k' + 2 : ℕ) : ℚ) * PowerSeries.C (3 : ℚ) =
          PowerSeries.C ((((k' + 2) * 3 : ℕ) : ℚ)) := by
        rw [← map_mul]; push_cast; rfl
      have hps1 : sinhM ^ (k' + 1) * sinhM = sinhM ^ (k' + 2) := (pow_succ sinhM (k' + 1)).symm
      have hps2 : sechM ^ (k' + 1) * sechM ^ 2 = sechM ^ (k' + 3) := by rw [← pow_add]
      calc
        expPS (-2) * sinhM ^ (k' + 1) *
            (PowerSeries.C ((k' + 2 : ℕ) : ℚ) * sechM ^ (k' + 1) *
              (-PowerSeries.C (3 : ℚ) * sinhM * sechM ^ 2))
          = -(PowerSeries.C ((k' + 2 : ℕ) : ℚ) * PowerSeries.C (3 : ℚ)) *
              (expPS (-2) * (sinhM ^ (k' + 1) * sinhM) * (sechM ^ (k' + 1) * sechM ^ 2)) := by ring
        _ = -PowerSeries.C ((((k' + 2) * 3 : ℕ) : ℚ)) *
              (expPS (-2) * sinhM ^ (k' + 2) * sechM ^ (k' + 3)) := by rw [hcm, hps1, hps2]
    rw [add_mul, hmid, hlast, map_neg]
    ring

theorem coeff_sinhM_pow_lt (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n (sinhM ^ k) = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ, coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases heq : i = n
    · subst heq; simp [coeff_zero_sinhM]
    · rw [ih i (by omega), zero_mul]

theorem coeff_sinhM_pow_diag (k : ℕ) :
    PowerSeries.coeff k (sinhM ^ k) = (3 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range k, PowerSeries.coeff i (sinhM ^ k) * PowerSeries.coeff (k + 1 - i) sinhM = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [coeff_sinhM_pow_lt k i (Finset.mem_range.mp hi), zero_mul])
    rw [h0, zero_add, Nat.sub_self, coeff_zero_sinhM, mul_zero, add_zero,
      show k + 1 - k = 1 by omega, coeff_one_sinhM, ih, pow_succ]

theorem coeff_uPS_lt (k n : ℕ) (h : n < k) :
    PowerSeries.coeff n (uPS k) = 0 := by
  unfold uPS
  rw [mul_assoc, coeff_mul_eq_sum_range]
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h2 : PowerSeries.coeff (n - i) (sinhM ^ k * sechM ^ (k + 1)) = 0 := by
    rw [coeff_mul_eq_sum_range]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have hjle : j ≤ n - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_sinhM_pow_lt k j (by omega), zero_mul]
  rw [h2, mul_zero]

theorem coeff_uPS_diag (k : ℕ) :
    PowerSeries.coeff k (uPS k) = (3 : ℚ) ^ k := by
  unfold uPS
  have hc0_e : PowerSeries.coeff 0 (expPS (-2)) = 1 := by simp [coeff_expPS]
  have hc0_s : PowerSeries.coeff 0 (sechM ^ (k + 1)) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      sechM, coeff_zero_invUnit1, one_pow]
  have hprod : PowerSeries.coeff k (sinhM ^ k * sechM ^ (k + 1)) = (3 : ℚ) ^ k := by
    rw [coeff_mul_eq_sum_range, Finset.sum_range_succ]
    have h0 : ∑ i ∈ Finset.range k, PowerSeries.coeff i (sinhM ^ k) * PowerSeries.coeff (k - i) (sechM ^ (k + 1)) = 0 :=
      Finset.sum_eq_zero (fun i hi => by
        rw [coeff_sinhM_pow_lt k i (Finset.mem_range.mp hi), zero_mul])
    rw [h0, zero_add, Nat.sub_self, coeff_sinhM_pow_diag k, hc0_s, mul_one]
  rw [mul_assoc, coeff_mul_eq_sum_range, Finset.sum_range_succ']
  have htail : ∑ i ∈ Finset.range k,
        PowerSeries.coeff (i + 1) (expPS (-2)) *
          PowerSeries.coeff (k - (i + 1)) (sinhM ^ k * sechM ^ (k + 1)) = 0 := by
    refine Finset.sum_eq_zero (fun i hi => ?_)
    have hilt : i < k := Finset.mem_range.mp hi
    have h2 : PowerSeries.coeff (k - (i + 1)) (sinhM ^ k * sechM ^ (k + 1)) = 0 := by
      rw [coeff_mul_eq_sum_range]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hjle : j ≤ k - (i + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_sinhM_pow_lt k j (by omega), zero_mul]
    rw [h2, mul_zero]
  rw [htail, zero_add, Nat.sub_zero, hc0_e, one_mul, hprod]

/-- Normalized Laplace transform `Uhat k`:
`coeff n (Uhat k) = ((n + k)! / (k! * 3^k)) * coeff (n + k) (uPS k)`. -/
noncomputable def Uhat (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (((k.factorial : ℚ) * (3 : ℚ) ^ k)⁻¹) *
    (((n + k).factorial : ℚ) * PowerSeries.coeff (n + k) (uPS k)))

theorem coeff_zero_Uhat (k : ℕ) : PowerSeries.coeff 0 (Uhat k) = 1 := by
  simp only [Uhat, PowerSeries.coeff_mk, zero_add, coeff_uPS_diag]
  have hne : (k.factorial : ℚ) * (3 : ℚ) ^ k ≠ 0 := by positivity
  exact inv_mul_cancel₀ hne
theorem Uhat_rec_zero :
    (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat 0 +
      PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 * Uhat 1 = 1 := by
  ext n
  have hode := derivPS_uPS 0
  rw [if_pos rfl, zero_sub] at hode
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_zero,
      mul_zero, add_zero, sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero,
      coeff_zero_Uhat, PowerSeries.coeff_one, if_pos rfl]
  | succ n' =>
    have hc := congr_arg (PowerSeries.coeff n') hode
    simp only [derivPS, PowerSeries.coeff_mk, map_sub, map_neg, PowerSeries.coeff_C_mul] at hc
    rw [add_mul, one_mul, map_add, map_add, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n')]
    have hx1 : PowerSeries.coeff (n' + 1) (PowerSeries.C (2 : ℚ) * PowerSeries.X * Uhat 0) =
        (2 : ℚ) * PowerSeries.coeff n' (Uhat 0) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_succ]
    rw [hx1]
    cases n' with
    | zero =>
      have hx2 : PowerSeries.coeff 1 (PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 * Uhat 1) = 0 := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          coeff_X_mul_succ, coeff_X_mul_zero, mul_zero]
      rw [hx2, add_zero]
      simp only [Uhat, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
        Nat.cast_one, mul_one, inv_one, one_mul]
      have hu10 : PowerSeries.coeff 0 (uPS 1) = 0 := coeff_uPS_lt 1 0 (by omega)
      rw [hu10, mul_zero, sub_zero] at hc
      norm_num at hc ⊢
      linarith
    | succ r =>
      have hx2 : PowerSeries.coeff (r + 2) (PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 * Uhat 1) =
          (9 : ℚ) * PowerSeries.coeff r (Uhat 1) := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          coeff_X_mul_succ, coeff_X_mul_succ]
      rw [hx2]
      simp only [Uhat, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
        Nat.cast_one, mul_one, inv_one, one_mul, Nat.factorial_one, pow_one]
      have hfac : ((r + 2).factorial : ℚ) = ((r + 2 : ℕ) : ℚ) * ((r + 1).factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hne : (3 : ℚ) ≠ 0 := by norm_num
      have hc' : ((r + 2 : ℕ) : ℚ) * PowerSeries.coeff (r + 2) (uPS 0) =
          -(2 : ℚ) * PowerSeries.coeff (r + 1) (uPS 0) -
            (3 : ℚ) * PowerSeries.coeff (r + 1) (uPS 1) := by
        push_cast at hc ⊢; linarith
      have hidx : r + 1 + 1 = r + 2 := rfl
      rw [hidx, hfac, show ((r + 2 : ℕ) : ℚ) * ((r + 1).factorial : ℚ) * PowerSeries.coeff (r + 2) (uPS 0) =
        ((r + 1).factorial : ℚ) * (((r + 2 : ℕ) : ℚ) * PowerSeries.coeff (r + 2) (uPS 0)) by ring, hc']
      field_simp [hne]
      ring

theorem Uhat_rec_succ (k : ℕ) :
    (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat (k + 1) +
      PowerSeries.C ((9 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k + 2) =
      Uhat k := by
  ext n
  have hode := derivPS_uPS (k + 1)
  rw [if_neg (by omega : k + 1 ≠ 0), Nat.add_sub_cancel] at hode
  cases n with
  | zero =>
    rw [add_mul, one_mul, map_add, map_add, mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_zero,
      mul_zero, add_zero, sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc,
      PowerSeries.coeff_C_mul, coeff_X_mul_zero, mul_zero, add_zero,
      coeff_zero_Uhat, coeff_zero_Uhat]
  | succ n' =>
    have hc := congr_arg (PowerSeries.coeff (n' + (k + 1))) hode
    simp only [derivPS, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_C_mul] at hc
    rw [add_mul, one_mul, map_add, map_add]
    have hx1 : PowerSeries.coeff (n' + 1) (PowerSeries.C (2 : ℚ) * PowerSeries.X * Uhat (k + 1)) =
        (2 : ℚ) * PowerSeries.coeff n' (Uhat (k + 1)) := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, coeff_X_mul_succ]
    rw [hx1]
    have hne_fac : (k.factorial : ℚ) ≠ 0 := by positivity
    have hne_k1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne_k2 : ((k + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne_m : (3 : ℚ) ≠ 0 := by norm_num
    have hne_mk : (3 : ℚ) ^ k ≠ 0 := by positivity
    cases n' with
    | zero =>
      have hx2 : PowerSeries.coeff 1
          (PowerSeries.C ((9 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k + 2)) = 0 := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          coeff_X_mul_succ, coeff_X_mul_zero, mul_zero]
      rw [hx2, add_zero]
      simp only [Uhat, PowerSeries.coeff_mk, zero_add]
      have hu2 : PowerSeries.coeff (k + 1) (uPS (k + 2)) = 0 := coeff_uPS_lt (k + 2) (k + 1) (by omega)
      simp only [zero_add] at hc
      rw [hu2, mul_zero, sub_zero] at hc
      have hidx : 1 + (k + 1) = (k + 1) + 1 := by omega
      have hidx2 : 1 + k = k + 1 := by omega
      rw [hidx, hidx2, Nat.factorial_succ (k + 1), Nat.factorial_succ k, pow_succ (3 : ℚ) k]
      push_cast at hc ⊢
      have hc2 : (((k : ℚ) + 1 + 1) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) =
          ((k : ℚ) + 1) * 3 * PowerSeries.coeff (k + 1) (uPS k) -
            2 * PowerSeries.coeff (k + 1) (uPS (k + 1)) := by
        linear_combination hc
      have hmul_lhs : ((k : ℚ) + 1 + 1) * ((k + 1).factorial : ℚ) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1)) =
          ((k + 1).factorial : ℚ) * (((k : ℚ) + 1 + 1) * PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) := by ring
      rw [Nat.factorial_succ k] at hmul_lhs
      push_cast at hmul_lhs
      have heq1 : (((k : ℚ) + 1 + 1) * (((k : ℚ) + 1) * (k.factorial : ℚ)) *
            PowerSeries.coeff (k + 1 + 1) (uPS (k + 1))) =
          (((k : ℚ) + 1) * (k.factorial : ℚ)) *
            (((k : ℚ) + 1) * 3 * PowerSeries.coeff (k + 1) (uPS k) -
              2 * PowerSeries.coeff (k + 1) (uPS (k + 1))) := by
        rw [← hc2]; ring
      rw [heq1]
      field_simp [hne_fac, hne_k1, hne_m, hne_mk]
      ring
    | succ r =>
      have hx2 : PowerSeries.coeff (r + 2)
          (PowerSeries.C ((9 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k + 2)) =
          ((9 * (k + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.coeff r (Uhat (k + 2)) := by
        rw [sq (PowerSeries.X : PowerSeries ℚ), mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
          coeff_X_mul_succ, coeff_X_mul_succ]
      rw [hx2]
      simp only [Uhat, PowerSeries.coeff_mk]
      have hidx1 : r + 2 + (k + 1) = (r + 1 + (k + 1)) + 1 := by omega
      have hidx2 : r + 2 + k = r + 1 + (k + 1) := by omega
      have hidx3 : r + (k + 2) = r + 1 + (k + 1) := by omega
      rw [hidx1, hidx2, hidx3, Nat.factorial_succ (r + 1 + (k + 1)),
        Nat.factorial_succ (k + 1), Nat.factorial_succ k,
        pow_succ (3 : ℚ) (k + 1), pow_succ (3 : ℚ) k]
      push_cast at hc ⊢
      have hrep : (((r : ℚ) + 1 + ((k : ℚ) + 1) + 1) * PowerSeries.coeff (r + 1 + (k + 1) + 1) (uPS (k + 1))) =
          ((k : ℚ) + 1) * 3 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS k) -
            2 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 1)) -
            ((k : ℚ) + 2) * 3 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 2)) := by
        linear_combination hc
      have heq1 : (((r : ℚ) + 1 + ((k : ℚ) + 1) + 1) * ((r + 1 + (k + 1)).factorial : ℚ) *
            PowerSeries.coeff (r + 1 + (k + 1) + 1) (uPS (k + 1))) =
          ((r + 1 + (k + 1)).factorial : ℚ) *
            (((k : ℚ) + 1) * 3 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS k) -
              2 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 1)) -
              ((k : ℚ) + 2) * 3 * PowerSeries.coeff (r + 1 + (k + 1)) (uPS (k + 2))) := by
        rw [← hrep]; ring
      rw [heq1]
      field_simp [hne_fac, hne_k1, hne_k2, hne_m, hne_mk]
      ring

/-! ### Part 4: Exact Gladkovskii tails `exactT k` and proof of main theorem -/

noncomputable def exactT : ℕ → PowerSeries ℚ
  | 0 => (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat 0
  | k + 1 => (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat (k + 1) * invUnit1 (Uhat k)

theorem coeff_zero_one_add_cX :
    PowerSeries.coeff 0 (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) = 1 := by
  simp

theorem coeff_zero_exactT (k : ℕ) : PowerSeries.coeff 0 (exactT k) = 1 := by
  cases k with
  | zero =>
    unfold exactT
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_one_add_cX, coeff_zero_Uhat, mul_one]
  | succ k' =>
    unfold exactT
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_one_add_cX, coeff_zero_Uhat, coeff_zero_invUnit1, mul_one, mul_one]

theorem exactT_step (k : ℕ) : exactT k = gladStep k (exactT (k + 1)) := by
  set a : PowerSeries ℚ := PowerSeries.C ((9 * (k + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2
  set b : PowerSeries ℚ := (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2
  have hb0 : PowerSeries.coeff 0 b = 1 := by
    dsimp only [b]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_zero_one_add_cX, one_pow]
  have ha0 : PowerSeries.coeff 0 a = 0 := by
    dsimp only [a]; rw [sq (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_C_mul, coeff_X_mul_zero, mul_zero]
  have hden0 : PowerSeries.coeff 0 (a + b * invUnit1 (exactT (k + 1))) = 1 := by
    rw [map_add, ha0, zero_add, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      hb0, coeff_zero_invUnit1, mul_one]
  have hinv_den := mul_invUnit1 (a + b * invUnit1 (exactT (k + 1))) hden0
  have hinv_tk1 := mul_invUnit1 (exactT (k + 1)) (coeff_zero_exactT (k + 1))
  have hkey : exactT k * (b + a * exactT (k + 1)) = b := by
    cases k with
    | zero =>
      dsimp only [a, b, exactT]
      have hrec := Uhat_rec_zero
      have hinv0 := mul_invUnit1 (Uhat 0) (coeff_zero_Uhat 0)
      have hm1 : ((9 * (0 + 1) ^ 2 : ℕ) : ℚ) = (9 : ℚ) := by norm_num
      rw [hm1]
      calc
        (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat 0 *
            ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 +
              PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 *
                ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat 1 * invUnit1 (Uhat 0)))
          = (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 *
              ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat 0 +
                PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 * Uhat 1 * (Uhat 0 * invUnit1 (Uhat 0))) := by ring
        _ = (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 *
              ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat 0 +
                PowerSeries.C (9 : ℚ) * PowerSeries.X ^ 2 * Uhat 1 * 1) := by rw [hinv0]
        _ = (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 * 1 := by rw [mul_one, hrec]
        _ = (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 := mul_one _
    | succ k' =>
      dsimp only [a, b, exactT]
      have hrec := Uhat_rec_succ k'
      have hinv0 := mul_invUnit1 (Uhat k') (coeff_zero_Uhat k')
      have hinv1 := mul_invUnit1 (Uhat (k' + 1)) (coeff_zero_Uhat (k' + 1))
      calc
        (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat (k' + 1) * invUnit1 (Uhat k') *
            ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 +
              PowerSeries.C ((9 * (k' + 1 + 1) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 *
                ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat (k' + 2) * invUnit1 (Uhat (k' + 1))))
          = (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 (Uhat k') *
              ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat (k' + 1) +
                PowerSeries.C ((9 * (k' + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k' + 2) *
                  (Uhat (k' + 1) * invUnit1 (Uhat (k' + 1)))) := by ring
        _ = (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 * invUnit1 (Uhat k') *
              ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat (k' + 1) +
                PowerSeries.C ((9 * (k' + 2) ^ 2 : ℕ) : ℚ) * PowerSeries.X ^ 2 * Uhat (k' + 2) * 1) := by rw [hinv1]
        _ = (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 * (Uhat k' * invUnit1 (Uhat k')) := by
              rw [mul_one, hrec]; ring
        _ = (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) ^ 2 := by rw [hinv0, mul_one]
  -- Now deduce `exactT k = 1 - a * invUnit1 (a + b * invUnit1 (exactT (k + 1)))`!
  have hmul_den : exactT k * (a + b * invUnit1 (exactT (k + 1))) = b * invUnit1 (exactT (k + 1)) := by
    calc
      exactT k * (a + b * invUnit1 (exactT (k + 1)))
        = exactT k * (b + a * exactT (k + 1)) * invUnit1 (exactT (k + 1)) := by
            linear_combination -exactT k * a * hinv_tk1
      _ = b * invUnit1 (exactT (k + 1)) := by rw [hkey]
  unfold gladStep
  dsimp only
  change exactT k = 1 - a * invUnit1 (a + b * invUnit1 (exactT (k + 1)))
  calc
    exactT k = exactT k * 1 := (mul_one _).symm
    _ = exactT k * ((a + b * invUnit1 (exactT (k + 1))) *
          invUnit1 (a + b * invUnit1 (exactT (k + 1)))) := by rw [hinv_den]
    _ = (exactT k * (a + b * invUnit1 (exactT (k + 1)))) *
          invUnit1 (a + b * invUnit1 (exactT (k + 1))) := by ring
    _ = (b * invUnit1 (exactT (k + 1))) *
          invUnit1 (a + b * invUnit1 (exactT (k + 1))) := by rw [hmul_den]
    _ = (a + b * invUnit1 (exactT (k + 1))) * invUnit1 (a + b * invUnit1 (exactT (k + 1))) -
          a * invUnit1 (a + b * invUnit1 (exactT (k + 1))) := by ring
    _ = 1 - a * invUnit1 (a + b * invUnit1 (exactT (k + 1))) := by rw [hinv_den]

theorem gladFold_exactT (k d : ℕ) :
    gladFold k d (exactT (k + d)) = exactT k := by
  induction d generalizing k with
  | zero => simp [gladFold]
  | succ d ih =>
    simp only [gladFold]
    have hidx : k + 1 + d = k + (d + 1) := by omega
    rw [← hidx, ih (k + 1)]
    exact (exactT_step k).symm


theorem glad_coeff (n N : ℕ) (hn : n ≤ 2 * N) :
    PowerSeries.coeff n (gladGF N) = -PowerSeries.coeff n (Uhat 0) := by
  unfold gladGF
  rw [map_neg]
  congr 1
  have hc0 : PowerSeries.coeff 0 (1 : PowerSeries ℚ) = PowerSeries.coeff 0 (exactT N) := by
    rw [PowerSeries.coeff_one, if_pos rfl, coeff_zero_exactT]
  have hcongr := gladFold_congr 0 N 1 (exactT N) hc0
  have hmul := mul_congr_le (gladFold 0 N 1) (gladFold 0 N (exactT N))
    (invUnit1 (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X))
    (invUnit1 (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X)) (2 * N)
    hcongr (fun _ _ => rfl) n hn
  rw [hmul]
  have hfold := gladFold_exactT 0 N
  rw [Nat.zero_add] at hfold
  rw [hfold]
  have hU0 : exactT 0 * invUnit1 (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) = Uhat 0 := by
    unfold exactT
    have hinv := mul_invUnit1 (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) coeff_zero_one_add_cX
    calc
      (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) * Uhat 0 *
          invUnit1 (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X)
        = Uhat 0 * ((1 + PowerSeries.C (2 : ℚ) * PowerSeries.X) *
            invUnit1 (1 + PowerSeries.C (2 : ℚ) * PowerSeries.X)) := by ring
      _ = Uhat 0 * 1 := by rw [hinv]
      _ = Uhat 0 := mul_one _
  rw [hU0]

theorem Uhat_zero_coeff (n : ℕ) :
    PowerSeries.coeff n (Uhat 0) = (n.factorial : ℚ) * PowerSeries.coeff n (uPS 0) := by
  simp only [Uhat, PowerSeries.coeff_mk, Nat.add_zero, Nat.factorial_zero, pow_zero,
    Nat.cast_one, mul_one, inv_one, one_mul]

/-! ## Part 5: the two Euler-type sequences

`s n = n! [t^n] exp(-2t) sech(3t)` and `s' n = n! [t^n] exp(t) sech(3t)`
(that is, `6^n E_n(1/6)` and `6^n E_n(2/3)`). -/

noncomputable def s (n : ℕ) : ℚ := (n.factorial : ℚ) * PowerSeries.coeff n (uPS 0)

noncomputable def s' (n : ℕ) : ℚ := (n.factorial : ℚ) * PowerSeries.coeff n (expPS 1 * sechM)

theorem egf_shift (r : ℚ) (F : PowerSeries ℚ) (n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n (expPS r * F) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℚ) * r ^ (n - k) * ((k.factorial : ℚ) * PowerSeries.coeff k F) := by
  rw [mul_comm (expPS r) F, coeff_mul_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_expPS]
  have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have h1 : ((n - k).factorial : ℚ) ≠ 0 := by positivity
  rw [← hch]
  field_simp

theorem uPS_zero : uPS 0 = expPS (-2) * sechM := by
  simp [uPS]

theorem F1 : expPS 3 * uPS 0 = expPS 1 * sechM := by
  rw [uPS_zero, ← mul_assoc, expPS_mul]
  norm_num

theorem F2 : expPS 3 * (expPS 1 * sechM) = PowerSeries.C (2 : ℚ) * expPS 1 - uPS 0 := by
  rw [uPS_zero]
  have h13 : expPS (1 : ℚ) * expPS (-3) = expPS (-2) := by
    rw [expPS_mul]; norm_num
  have hC : PowerSeries.C (2 : ℚ) * PowerSeries.C (1 / 2 : ℚ) = 1 := by
    rw [← map_mul]; norm_num
  have h := coshM_mul_sechM
  unfold coshM at h
  have hcs : (expPS 3 + expPS (-3)) * sechM = PowerSeries.C (2 : ℚ) := by
    linear_combination (PowerSeries.C (2 : ℚ)) * h - ((expPS 3 + expPS (-3)) * sechM) * hC
  linear_combination (expPS 1) * hcs - sechM * h13

theorem sum_s (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (3 : ℚ) ^ (n - k) * s k = s' n := by
  unfold s s'
  rw [← egf_shift, F1]

theorem sum_s' (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * (3 : ℚ) ^ (n - k) * s' k = 2 - s n := by
  unfold s s'
  rw [← egf_shift, F2, map_sub, PowerSeries.coeff_C_mul, coeff_expPS, mul_sub]
  have h1 : (n.factorial : ℚ) ≠ 0 := by positivity
  congr 1
  rw [one_pow]
  field_simp

/-! ## Part 6: the generalized Eulerian polynomials `A_{n,3}`

New in this file: `Sum_m c n m x^m = (1 - x)^(n+1) Sum_j (3j+1)^n x^j`, hence a derivative-free
recurrence that can be evaluated at `x = I`. -/

/-- Coefficients of `A_{n,3}(x)`: `c n m = B(n+1, m + 1/3, 3)`. -/
def c (n m : ℕ) : ℚ := B 3 (n + 1) ((m : ℚ) + 1 / 3)

theorem B_out : ∀ n : ℕ, ∀ u : ℚ, (u < 0 ∨ (n : ℚ) + 1 ≤ u) → B 3 (n + 1) u = 0 := by
  intro n
  induction n with
  | zero =>
    intro u hu
    have hu' : u < 0 ∨ 1 ≤ u := by
      rcases hu with h | h
      · exact Or.inl h
      · right; simpa using h
    simp only [B]
    rw [if_pos hu']
  | succ n ih =>
    intro u hu
    simp only [B]
    rcases hu with h | h
    · rw [ih u (Or.inl h), ih (u - 1) (Or.inl (by linarith))]
      ring
    · push_cast at h
      rw [ih u (Or.inr (by linarith)), ih (u - 1) (Or.inr (by linarith))]
      ring

theorem c_zero (m : ℕ) : c 0 m = if m = 0 then 1 else 0 := by
  unfold c
  simp only [B]
  cases m with
  | zero =>
    have h : ¬ ((((0 : ℕ) : ℚ) + 1 / 3 < 0) ∨ (1 : ℚ) ≤ ((0 : ℕ) : ℚ) + 1 / 3) := by norm_num
    rw [if_neg h]
    simp
  | succ m =>
    have h : ((((m + 1 : ℕ) : ℚ) + 1 / 3 < 0) ∨ (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) + 1 / 3) := by
      right
      have : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
      push_cast
      linarith
    rw [if_pos h]
    simp

theorem c_out (n m : ℕ) (h : n < m) : c n m = 0 := by
  unfold c
  apply B_out
  right
  have : ((n + 1 : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast h
  push_cast at this
  linarith

theorem c_rec_zero (n : ℕ) : c (n + 1) 0 = c n 0 := by
  unfold c
  simp only [B]
  rw [B_out n ((((0 : ℕ) : ℚ) + 1 / 3) - 1) (Or.inl (by norm_num))]
  push_cast
  ring

theorem c_rec_succ (n m : ℕ) :
    c (n + 1) (m + 1) = (3 * (m : ℚ) + 4) * c n (m + 1) + (3 * (n : ℚ) + 2 - 3 * (m : ℚ)) * c n m := by
  unfold c
  simp only [B]
  have hu : (((m + 1 : ℕ) : ℚ) + 1 / 3) - 1 = (m : ℚ) + 1 / 3 := by push_cast; ring
  rw [hu]
  push_cast
  ring

open PowerSeries

noncomputable def Pser (n : ℕ) : PowerSeries ℚ := PowerSeries.mk (c n)

noncomputable def Rs (n : ℕ) : PowerSeries ℚ := PowerSeries.mk (fun j => (3 * (j : ℚ) + 1) ^ n)

theorem E1 (n : ℕ) :
    Pser (n + 1) = (1 + (3 * (n : PowerSeries ℚ) + 2) * X) * Pser n
      + 3 * X * (1 - X) * derivative ℚ (Pser n) := by
  have h3 : (3 : PowerSeries ℚ) = C (3 : ℚ) := (map_ofNat (C (R := ℚ)) 3).symm
  have h2 : (2 : PowerSeries ℚ) = C (2 : ℚ) := (map_ofNat (C (R := ℚ)) 2).symm
  have hn : (3 * (n : PowerSeries ℚ) + 2) = C (3 * (n : ℚ) + 2) := by
    rw [map_add, map_mul, map_natCast, ← h3, ← h2]
  have hexp : (1 + (3 * (n : PowerSeries ℚ) + 2) * X) * Pser n
      + 3 * X * (1 - X) * derivative ℚ (Pser n)
      = Pser n + C (3 * (n : ℚ) + 2) * (X * Pser n) + C (3 : ℚ) * (X * derivative ℚ (Pser n))
        - C (3 : ℚ) * (X * (X * derivative ℚ (Pser n))) := by
    rw [hn, h3]; ring
  rw [hexp]
  have ha : ∃ a : ℚ, a = 3 * (n : ℚ) + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ := ha
  rw [← ha]
  ext m
  cases m with
  | zero =>
    simp only [map_add, map_sub, coeff_C_mul, coeff_zero_X_mul, Pser, coeff_mk]
    rw [c_rec_zero]
    ring
  | succ m' =>
    cases m' with
    | zero =>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_zero_X_mul,
        coeff_derivative, Pser, coeff_mk, zero_add]
      rw [c_rec_succ, ha]
      push_cast
      ring
    | succ m'' =>
      simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, Pser, coeff_mk]
      rw [c_rec_succ, ha]
      push_cast
      ring

theorem E2 (n : ℕ) : Rs (n + 1) = Rs n + 3 * X * derivative ℚ (Rs n) := by
  have h3 : (3 : PowerSeries ℚ) = C (3 : ℚ) := (map_ofNat (C (R := ℚ)) 3).symm
  rw [h3, mul_assoc]
  ext j
  cases j with
  | zero =>
    simp only [map_add, coeff_C_mul, coeff_zero_X_mul, Rs, coeff_mk]
    simp
  | succ j' =>
    simp only [map_add, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, Rs, coeff_mk]
    push_cast
    ring

theorem Pser_eq (n : ℕ) : Pser n = (1 - X) ^ (n + 1) * Rs n := by
  induction n with
  | zero =>
    ext m
    rw [zero_add, pow_one, sub_mul, one_mul, map_sub]
    cases m with
    | zero =>
      simp only [coeff_zero_X_mul, Pser, Rs, coeff_mk, c_zero]
      simp
    | succ m' =>
      simp only [coeff_succ_X_mul, Pser, Rs, coeff_mk, c_zero]
      simp
  | succ n ih =>
    have hD1 : derivative ℚ (1 - X : PowerSeries ℚ) = -1 := by
      rw [map_sub]; simp
    rw [E1, ih, E2]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, hD1, smul_eq_mul, nsmul_eq_mul,
      Nat.add_sub_cancel]
    push_cast
    ring

theorem E3 (n : ℕ) :
    Rs n = 1 + X * ∑ k ∈ Finset.range (n + 1),
      C ((n.choose k : ℚ) * (3 : ℚ) ^ (n - k)) * Rs k := by
  ext j
  cases j with
  | zero =>
    simp only [map_add, coeff_zero_X_mul, Rs, coeff_mk]
    simp
  | succ j' =>
    simp only [map_add, coeff_succ_X_mul, map_sum, coeff_C_mul, Rs, coeff_mk]
    have h := add_pow (3 * (j' : ℚ) + 1) 3 n
    have hl : (3 * (((j' + 1 : ℕ) : ℚ)) + 1) ^ n = (3 * (j' : ℚ) + 1 + 3) ^ n := by
      push_cast; ring
    rw [hl, h]
    simp only [coeff_one]
    rw [if_neg (Nat.succ_ne_zero j'), zero_add]
    refine Finset.sum_congr rfl ?_
    intro k _
    ring

theorem star_ps (n : ℕ) :
    Pser n = (1 - X) ^ (n + 1) + X * ∑ k ∈ Finset.range (n + 1),
      C ((n.choose k : ℚ) * (3 : ℚ) ^ (n - k)) * (1 - X) ^ (n - k) * Pser k := by
  have h1 : Pser n = (1 - X) ^ (n + 1) * (1 + X * ∑ k ∈ Finset.range (n + 1),
      C ((n.choose k : ℚ) * (3 : ℚ) ^ (n - k)) * Rs k) := by
    rw [← E3]; exact Pser_eq n
  rw [h1, mul_add, mul_one]
  congr 1
  rw [← mul_assoc, mul_comm ((1 - X) ^ (n + 1)) X, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hp : ((1 : PowerSeries ℚ) - X) ^ (n + 1) = (1 - X) ^ (n - k) * (1 - X) ^ (k + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [Pser_eq k, hp]
  ring

open Polynomial in
/-- `A_{n,3}` as a polynomial. -/
noncomputable def Ppoly (n : ℕ) : Polynomial ℚ :=
  ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (c n m)

theorem Ppoly_coe (n : ℕ) : ((Ppoly n : Polynomial ℚ) : PowerSeries ℚ) = Pser n := by
  ext m
  rw [Polynomial.coeff_coe]
  simp only [Ppoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Pser, coeff_mk]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) m (fun j => c n j)]
  split_ifs with h
  · rfl
  · rw [c_out n m (by have := Finset.mem_range.not.mp h; omega)]

theorem star_poly (n : ℕ) :
    Ppoly n = (1 - Polynomial.X) ^ (n + 1) + Polynomial.X * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((n.choose k : ℚ) * (3 : ℚ) ^ (n - k)) * (1 - Polynomial.X) ^ (n - k)
        * Ppoly k := by
  apply Polynomial.coe_injective
  have hφ : ∀ p : Polynomial ℚ, ((p : Polynomial ℚ) : PowerSeries ℚ)
      = Polynomial.coeToPowerSeries.ringHom p := fun p => rfl
  rw [hφ, hφ]
  simp only [map_add, map_mul, map_pow, map_sub, map_one, map_sum]
  simp only [← hφ, Polynomial.coe_X, Polynomial.coe_C, Ppoly_coe]
  have h := star_ps n
  simp only [map_mul, map_pow] at h
  exact h

/-! ## Part 7: evaluation at `x = I` and the main theorem -/

theorem aeval_Ppoly (n : ℕ) : Polynomial.aeval Complex.I (Ppoly n) = eulerianAtI n := by
  unfold Ppoly eulerianAtI
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [Polynomial.aeval_monomial]
  rfl

theorem p_rec (n : ℕ) :
    eulerianAtI n = (1 - Complex.I) ^ (n + 1) + Complex.I * ∑ k ∈ Finset.range (n + 1),
      (((n.choose k : ℚ) * (3 : ℚ) ^ (n - k) : ℚ) : ℂ) * (1 - Complex.I) ^ (n - k)
        * eulerianAtI k := by
  have h := congrArg (Polynomial.aeval Complex.I) (star_poly n)
  simp only [map_add, map_mul, map_pow, map_sub, map_one, map_sum, Polynomial.aeval_X,
    Polynomial.aeval_C, aeval_Ppoly] at h
  rw [h]
  congr 2
  refine Finset.sum_congr rfl ?_
  intro k _
  simp

theorem one_sub_I_ne : (1 : ℂ) - Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

/-- The closed form of `A_{n,3}(I)`. -/
noncomputable def q (n : ℕ) : ℂ :=
  (1 - Complex.I) ^ (n + 1) * (((s n : ℚ) : ℂ) + Complex.I * ((s' n : ℚ) : ℂ)) / 2

theorem q_rec (n : ℕ) :
    q n = (1 - Complex.I) ^ (n + 1) + Complex.I * ∑ k ∈ Finset.range (n + 1),
      (((n.choose k : ℚ) * (3 : ℚ) ^ (n - k) : ℚ) : ℂ) * (1 - Complex.I) ^ (n - k) * q k := by
  have hs : ∑ k ∈ Finset.range (n + 1),
      (((n.choose k : ℚ) * (3 : ℚ) ^ (n - k) : ℚ) : ℂ) * ((s k : ℚ) : ℂ) = ((s' n : ℚ) : ℂ) := by
    have := congrArg (fun x : ℚ => (x : ℂ)) (sum_s n)
    simp only [Rat.cast_sum, Rat.cast_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl ?_
    intro k _
    push_cast
    ring
  have hs' : ∑ k ∈ Finset.range (n + 1),
      (((n.choose k : ℚ) * (3 : ℚ) ^ (n - k) : ℚ) : ℂ) * ((s' k : ℚ) : ℂ)
        = 2 - ((s n : ℚ) : ℂ) := by
    have := congrArg (fun x : ℚ => (x : ℂ)) (sum_s' n)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat] at this
    rw [← this]
    refine Finset.sum_congr rfl ?_
    intro k _
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.range (n + 1),
      (((n.choose k : ℚ) * (3 : ℚ) ^ (n - k) : ℚ) : ℂ) * (1 - Complex.I) ^ (n - k) * q k
      = (1 - Complex.I) ^ (n + 1) / 2 *
          (((s' n : ℚ) : ℂ) + Complex.I * (2 - ((s n : ℚ) : ℂ))) := by
    rw [← hs, ← hs', Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hp : ((1 : ℂ) - Complex.I) ^ (n + 1) = (1 - Complex.I) ^ (n - k) * (1 - Complex.I) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    unfold q
    rw [hp]
    ring
  rw [hsum]
  unfold q
  linear_combination
    (-((1 - Complex.I) ^ (n + 1) / 2 * (2 - ((s n : ℚ) : ℂ)))) * Complex.I_mul_I

theorem p_eq_q (n : ℕ) : eulerianAtI n = q n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hp := p_rec n
    have hq := q_rec n
    rw [Finset.sum_range_succ] at hp hq
    have hsum : ∑ k ∈ Finset.range n,
        (((n.choose k : ℚ) * (3 : ℚ) ^ (n - k) : ℚ) : ℂ) * (1 - Complex.I) ^ (n - k)
          * eulerianAtI k
        = ∑ k ∈ Finset.range n,
        (((n.choose k : ℚ) * (3 : ℚ) ^ (n - k) : ℚ) : ℂ) * (1 - Complex.I) ^ (n - k) * q k := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [ih k (Finset.mem_range.mp hk)]
    rw [hsum] at hp
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one, Rat.cast_one,
      one_mul] at hp hq
    have h : (1 - Complex.I) * eulerianAtI n = (1 - Complex.I) * q n := by
      linear_combination hp - hq
    exact mul_left_cancel₀ one_sub_I_ne h

theorem a_eq (n : ℕ) : a n = -((s n : ℚ) : ℝ) := by
  unfold a
  rw [p_eq_q]
  have hz : (1 - Complex.I) ^ ((1 : ℤ) - (n : ℤ)) * q n
      = ((s' n : ℚ) : ℂ) - Complex.I * ((s n : ℚ) : ℂ) := by
    unfold q
    have h2 : (1 - Complex.I) ^ ((1 : ℤ) - (n : ℤ)) * (1 - Complex.I) ^ (n + 1)
        = (1 - Complex.I) ^ 2 := by
      rw [← zpow_natCast (1 - Complex.I) (n + 1), ← zpow_add₀ one_sub_I_ne,
        ← zpow_natCast (1 - Complex.I) 2]
      congr 1
      push_cast
      ring
    have h3 : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
      linear_combination Complex.I_mul_I
    calc (1 - Complex.I) ^ ((1 : ℤ) - (n : ℤ)) *
          ((1 - Complex.I) ^ (n + 1) * (((s n : ℚ) : ℂ) + Complex.I * ((s' n : ℚ) : ℂ)) / 2)
        = ((1 - Complex.I) ^ ((1 : ℤ) - (n : ℤ)) * (1 - Complex.I) ^ (n + 1))
            * (((s n : ℚ) : ℂ) + Complex.I * ((s' n : ℚ) : ℂ)) / 2 := by ring
      _ = ((s' n : ℚ) : ℂ) - Complex.I * ((s n : ℚ) : ℂ) := by
          rw [h2, h3]
          linear_combination (-((s' n : ℚ) : ℂ)) * Complex.I_mul_I
  rw [hz]
  simp

end OMA.A225147Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a225147.main := by
  intro n N hn
  rw [OMA.A225147Proof.glad_coeff n N hn, OMA.A225147Proof.Uhat_zero_coeff,
    OMA.A225147Proof.a_eq]
  unfold OMA.A225147Proof.s
  push_cast
  ring

-- The statement statements/oeis-a225147.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
