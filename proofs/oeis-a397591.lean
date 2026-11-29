import OMAStatements.S_oeis_a397591

/- The derivative normalization and the Catalan candidate follow the proof of
   Linear Exponents and the Parity of OEIS A397591 in trureturing.
   https://github.com/the-omega-institute/trureturing/blob/687878cf845802aba2692eeb304cb960d1306431/D5/S1/Recurrence/LinearRows/LinearExponentDyadicSupport.lean
   Here the Euler derivative keeps the normalization in a single degree, and
   uniqueness is applied directly to the reduction of the given integer series. -/

namespace Proof_S_oeis_a397591

open PowerSeries
open scoped BigOperators

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S]

private def geom (e : ℕ) : PowerSeries R := mk fun i => (e : R) ^ i

private theorem geom_const (e : ℕ) : constantCoeff (geom (R := R) e) = 1 := by
  simp [geom]

private theorem geom_mul (e : ℕ) : (1 - C (e : R) * X) * geom e = 1 := by
  ext i
  cases i with
  | zero => simp [geom]
  | succ i =>
    rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul]
    simp [geom, pow_succ, mul_comm]

private theorem geom_deriv (e : ℕ) :
    derivative R (geom e) = C (e : R) * (geom e) ^ 2 := by
  have h := congrArg (derivative R) (geom_mul (R := R) e)
  simp only [Derivation.map_sub, Derivation.leibniz, derivative_one, derivative_C,
    derivative_X, smul_eq_mul, mul_zero, mul_one, zero_sub] at h
  linear_combination
    geom (R := R) e * h - derivative R (geom e) * geom_mul (R := R) e

private def euler (F : PowerSeries R) : PowerSeries R := X * derivative R F

private theorem coeff_euler (n : ℕ) (F : PowerSeries R) :
    coeff n (euler F) = (n : R) * coeff n F := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private theorem euler_const (F : PowerSeries R) : constantCoeff (euler F) = 0 := by
  simp [euler]

private def factor (F G : PowerSeries R) : PowerSeries R :=
  F - euler F - X * (F * G)

private def row (F : PowerSeries R) (n : ℕ) : R :=
  coeff n (F ^ (n + 1) * geom (n + 1))

private def residual (F : PowerSeries R) (n : ℕ) : R :=
  coeff n ((F ^ n * geom (n + 1)) * factor F (geom (n + 1)))

-- The integer row is divisible by its exponent before reduction modulo two.
private theorem row_eq (F : PowerSeries R) (n : ℕ) :
    row F n = ((n : R) + 1) * residual F n := by
  let G : PowerSeries R := geom (n + 1)
  have hderiv : euler (F ^ (n + 1) * G) =
      C ((n : R) + 1) * ((F ^ n * G) * (euler F + X * (F * G))) := by
    unfold euler
    rw [Derivation.leibniz, derivative_pow, Nat.add_sub_cancel]
    change X * (F ^ (n + 1) * derivative R G +
      G * (((n + 1 : ℕ) : PowerSeries R) * F ^ n * derivative R F)) = _
    have hc : ((n + 1 : ℕ) : PowerSeries R) = C ((n : R) + 1) := by simp
    have hg : derivative R G = C ((n : R) + 1) * G ^ 2 := by
      simpa only [Nat.cast_add, Nat.cast_one, G] using geom_deriv (R := R) (n + 1)
    rw [hc, hg, pow_succ]
    ring
  have hr := congrArg (coeff n) hderiv
  rw [coeff_euler, coeff_C_mul] at hr
  have hn : residual F n = row F n -
      coeff n ((F ^ n * G) * (euler F + X * (F * G))) := by
    have h : (F ^ n * G) * factor F G =
        F ^ (n + 1) * G - (F ^ n * G) * (euler F + X * (F * G)) := by
      rw [factor, pow_succ]
      ring
    change coeff n ((F ^ n * G) * factor F G) = _
    rw [h, map_sub]
    rfl
  change (n : R) * row F n = _ at hr
  rw [hn]
  linear_combination -hr

private theorem geom_map (f : R →+* S) (e : ℕ) :
    (geom (R := R) e).map f = geom e := by
  ext n
  simp [geom]

private theorem euler_map (f : R →+* S) (F : PowerSeries R) :
    (euler F).map f = euler (F.map f) := by
  ext n
  simp [coeff_euler]

private theorem residual_map (f : R →+* S) (F : PowerSeries R) (n : ℕ) :
    residual (F.map f) n = f (residual F n) := by
  simp only [residual, factor, ← geom_map f, ← euler_map f, ← map_X f,
    ← map_pow, ← map_mul, ← map_sub, coeff_map]

private def Agree (n : ℕ) (F H : PowerSeries R) : Prop :=
  ∀ k < n, coeff k F = coeff k H

private theorem agree_iff (n : ℕ) (F H : PowerSeries R) :
    Agree n F H ↔ X ^ n ∣ F - H := by
  simp [Agree, X_pow_dvd_iff, map_sub, sub_eq_zero]

private theorem agree_pow {n : ℕ} {F H : PowerSeries R} (h : Agree n F H) (e : ℕ) :
    Agree n (F ^ e) (H ^ e) :=
  (agree_iff _ _ _).mpr ((agree_iff _ _ _).mp h |>.trans (sub_dvd_pow_sub_pow F H e))

private theorem agree_mul {n : ℕ} {F H B D : PowerSeries R}
    (h : Agree n F H) (h' : Agree n B D) : Agree n (F * B) (H * D) := by
  apply (agree_iff _ _ _).mpr
  have he : F * B - H * D = (F - H) * B + (B - D) * H := by ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_left ((agree_iff _ _ _).mp h) _)
    (dvd_mul_of_dvd_left ((agree_iff _ _ _).mp h') _)

private theorem leading_mul {n : ℕ} {F : PowerSeries R} (h : X ^ n ∣ F)
    (G : PowerSeries R) : coeff n (F * G) = coeff n F * constantCoeff G := by
  obtain ⟨H, rfl⟩ := h
  have hc (T : PowerSeries R) : coeff n (X ^ n * T) = constantCoeff T := by
    simpa only [zero_add, coeff_zero_eq_constantCoeff] using coeff_X_pow_mul T n 0
  rw [mul_assoc, hc, hc, map_mul]

private theorem coeff_mul_diff {n : ℕ} {F H B D : PowerSeries R}
    (h : Agree n F H) (h' : Agree n B D) :
    coeff n (F * B) - coeff n (H * D) =
      (coeff n F - coeff n H) * constantCoeff B +
      (coeff n B - coeff n D) * constantCoeff H := by
  rw [← map_sub, show F * B - H * D = (F - H) * B + (B - D) * H by ring, map_add,
    leading_mul ((agree_iff _ _ _).mp h), leading_mul ((agree_iff _ _ _).mp h'), map_sub, map_sub]

private theorem coeff_pow_diff {n : ℕ} {F H : PowerSeries R}
    (h : Agree n F H) (hF : constantCoeff F = 1) (hH : constantCoeff H = 1) (e : ℕ) :
    coeff n (F ^ e) - coeff n (H ^ e) = (e : R) * (coeff n F - coeff n H) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hc : constantCoeff (H ^ e) = 1 := by simp [hH]
    rw [pow_succ, pow_succ, coeff_mul_diff (agree_pow h e) h, hF, hc, ih]
    push_cast
    ring

private theorem residual_diff {n : ℕ} {F H : PowerSeries R}
    (h : Agree n F H) (hF : constantCoeff F = 1) (hH : constantCoeff H = 1) :
    residual F n - residual H n = coeff n F - coeff n H := by
  let G : PowerSeries R := geom (n + 1)
  have hG : constantCoeff G = 1 := geom_const _
  have hGG : Agree n G G := fun _ _ => rfl
  have hs (k : ℕ) (hk : k ≤ n) : coeff k (X * (F * G)) = coeff k (X * (H * G)) := by
    cases k with
    | zero => simp
    | succ k =>
      rw [coeff_succ_X_mul, coeff_succ_X_mul, agree_mul h hGG k (by omega)]
  have hf (k : ℕ) (hk : k ≤ n) :
      coeff k (factor F G) - coeff k (factor H G) =
        (1 - (k : R)) * (coeff k F - coeff k H) := by
    simp only [factor, map_sub, coeff_euler, hs k hk]
    ring
  have ha : Agree n (factor F G) (factor H G) := by
    intro k hk
    apply sub_eq_zero.mp
    rw [hf k hk.le, h k hk, sub_self, mul_zero]
  change coeff n (F ^ n * G * factor F G) - coeff n (H ^ n * G * factor H G) = _
  rw [coeff_mul_diff (agree_mul (agree_pow h n) hGG) ha,
    coeff_mul_diff (agree_pow h n) hGG, coeff_pow_diff h hF hH, hf n le_rfl]
  simp only [factor, map_sub, euler_const, map_mul, constantCoeff_X, sub_zero,
    hF, hH, hG, map_pow, one_pow, mul_one, sub_self]
  ring

private theorem residual_unique {F H : PowerSeries R}
    (hF : constantCoeff F = 1) (hH : constantCoeff H = 1)
    (h₁ : ∀ n, 0 < n → residual F n = 0)
    (h₂ : ∀ n, 0 < n → residual H n = 0) : F = H := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [coeff_zero_eq_constantCoeff, hF, hH]
    · have he := residual_diff ih hF hH
      rw [h₁ n hn, h₂ n hn, sub_self] at he
      exact sub_eq_zero.mp he.symm

private abbrev F₂ := ZMod 2

private local instance : CharP (PowerSeries F₂) 2 :=
  CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero (by
    simpa only [map_ofNat, map_zero] using
      congrArg (C (R := F₂)) (show (2 : F₂) = 0 by decide))

private theorem sq_expand (F : PowerSeries F₂) : F ^ 2 = expand 2 (by decide) F := by
  have h := MvPowerSeries.map_frobenius_expand (σ := Unit) (R := F₂) 2 (by decide) (f := F)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

private theorem sq_even (F : PowerSeries F₂) (n : ℕ) :
    coeff (2 * n) (F ^ 2) = coeff n F := by
  rw [sq_expand, coeff_expand_mul]

private theorem sq_odd (F : PowerSeries F₂) (n : ℕ) :
    coeff (2 * n + 1) (F ^ 2) = 0 := by
  rw [sq_expand, coeff_expand_of_not_dvd]
  omega

private theorem X_sq_even (F : PowerSeries F₂) (n : ℕ) :
    coeff (2 * n) (X * F ^ 2) = 0 := by
  cases n with
  | zero => simp
  | succ n => rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, coeff_succ_X_mul, sq_odd]

private def U : PowerSeries F₂ :=
  PowerSeries.catalanSeries.map (Nat.castRingHom F₂)

private theorem U_eq : U = 1 + X * U ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom F₂))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  simpa only [map_add, map_mul, map_pow, map_X, map_one, U, add_comm, mul_comm] using h.symm

private theorem U_const : constantCoeff U = 1 := by
  simpa using congrArg constantCoeff U_eq

private theorem U_support (n : ℕ) : coeff n U = 1 ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [coeff_zero_eq_constantCoeff, U_const, true_iff]
      exact ⟨0, by norm_num⟩
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hu := congrArg (coeff (2 * m)) U_eq
      simp only [map_add, coeff_one, if_neg hn.ne', X_sq_even, add_zero] at hu
      rw [hu]
      constructor
      · intro he
        exact (zero_ne_one he).elim
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk; omega
        | succ k => rw [pow_succ] at hk; omega
    · have hu := congrArg (coeff (2 * m + 1)) U_eq
      simp only [map_add, coeff_one, if_neg (by omega : 2 * m + 1 ≠ 0),
        coeff_succ_X_mul, sq_even, zero_add] at hu
      rw [hu, ih m (by omega)]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [pow_succ, ← hk]; omega⟩
      · rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k => rw [pow_succ] at hk; exact ⟨k, by omega⟩

private def E : PowerSeries F₂ := 1 + X
private def T : PowerSeries F₂ := 1 + X * U
private def B : PowerSeries F₂ := E ^ 2 * U

private theorem UT : U * T = 1 := by
  dsimp [T]
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) U_eq

private theorem BT : B * T = E ^ 2 := by
  rw [B, mul_assoc, UT, mul_one]

private theorem B_const : constantCoeff B = 1 := by
  simp [B, E, U_const]

private theorem B_split : B = E ^ 2 + X * (E * U) ^ 2 := by
  unfold B
  linear_combination E ^ 2 * U_eq

private theorem EU_split : E * U = T ^ 2 + X * (1 + U) ^ 2 := by
  dsimp [E, T]
  simp only [CharTwo.add_sq, one_pow, mul_pow]
  linear_combination (1 + X) * U_eq

-- The even diagonal reduces to the diagonal at half its degree.
private theorem diagonal (m : ℕ) (hm : 0 < m) : coeff m (B ^ m * T) = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' m
    · have hT : T ^ 2 * U = T := by
        calc
          T ^ 2 * U = T * (U * T) := by ring
          _ = T := by rw [UT, mul_one]
      have hp : B ^ (2 * r) * T = (B ^ r * T) ^ 2 * U := by
        rw [mul_pow, mul_assoc, hT, show 2 * r = r * 2 by omega, pow_mul]
      have hs : (B ^ r * T) ^ 2 * U =
          (B ^ r * T) ^ 2 + X * ((B ^ r * T) * U) ^ 2 := by
        linear_combination (B ^ r * T) ^ 2 * U_eq
      rw [hp, hs, map_add, sq_even, X_sq_even, add_zero]
      exact ih r (by omega) (by omega)
    · have hp : B ^ (2 * r + 1) * T = (B ^ r * E) ^ 2 := by
        rw [pow_succ, mul_assoc, BT, show 2 * r = r * 2 by omega, pow_mul, mul_pow]
      rw [hp, sq_odd]

private theorem geom_congr {e f : ℕ} (h : (e : F₂) = (f : F₂)) :
    geom (R := F₂) e = geom f := by
  ext n
  simp [geom, h]

private theorem residual_even (m : ℕ) (hm : 0 < m) : residual B (2 * m) = 0 := by
  have hc : ((2 * m + 1 : ℕ) : F₂) = 1 := by
    simp [Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero]
  have hg : geom (R := F₂) (2 * m + 1) = geom 1 := geom_congr (by simpa using hc)
  have hE : E * geom (R := F₂) 1 = 1 := by
    simpa only [E, Nat.cast_one, map_one, one_mul, CharTwo.sub_eq_add] using
      geom_mul (R := F₂) 1
  have hB : B * geom (R := F₂) 1 = E * U := by
    unfold B
    linear_combination E * U * hE
  have hr : row B (2 * m) = 0 := by
    rw [row, hg, pow_succ, mul_assoc, hB, EU_split]
    have hp : B ^ (2 * m) * (T ^ 2 + X * (1 + U) ^ 2) =
        (B ^ m * T) ^ 2 + X * (B ^ m * (1 + U)) ^ 2 := by
      rw [show 2 * m = m * 2 by omega, pow_mul]
      ring
    rw [hp, map_add, sq_even, X_sq_even, add_zero, diagonal m hm]
  have h := row_eq B (2 * m)
  rw [← Nat.cast_add_one, hc, one_mul, hr] at h
  exact h.symm

private theorem residual_odd (m : ℕ) : residual B (2 * m + 1) = 0 := by
  have hc : ((2 * m + 1 + 1 : ℕ) : F₂) = 0 := by
    simp [Nat.cast_add, Nat.cast_mul, CharTwo.two_eq_zero, CharTwo.add_self_eq_zero]
  have hg : geom (R := F₂) (2 * m + 1 + 1) = 1 := by
    rw [geom_congr (f := 0) (by simpa using hc)]
    ext n
    simp [geom, zero_pow_eq]
  have hd : derivative F₂ B = (E * U) ^ 2 := by
    rw [B_split, Derivation.map_add, Derivation.leibniz, derivative_pow, derivative_pow]
    simp [smul_eq_mul, CharTwo.two_eq_zero]
  have hf : factor B 1 = E ^ 2 + X * B := by
    rw [factor, euler, hd, mul_one, CharTwo.sub_eq_add, CharTwo.sub_eq_add]
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) B_split
  have hp : B * factor B 1 = (E ^ 2) ^ 2 := by
    rw [hf, B]
    linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) E ^ 4 * U_eq
  rw [residual, hg, mul_one, pow_succ, mul_assoc, hp, show 2 * m = m * 2 by omega,
    pow_mul, ← mul_pow, show m * 2 + 1 = 2 * m + 1 by omega, sq_odd]

private theorem B_residual (n : ℕ) (hn : 0 < n) : residual B n = 0 := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · exact residual_even m (by omega)
  · exact residual_odd m

private theorem B_coeff (n : ℕ) (hn : 3 < n) :
    coeff n B = coeff n U + coeff (n - 2) U := by
  rw [B, E, CharTwo.add_sq, one_pow, add_mul, one_mul, map_add,
    coeff_X_pow_mul', if_pos (by omega : 2 ≤ n)]

private theorem four_dvd_two_pow {k : ℕ} (hk : 1 < k) : 4 ∣ (2 : ℕ) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [pow_add]
  exact dvd_mul_left 4 (2 ^ j)

private theorem large_power {k t : ℕ} (ht : 2 < t) (h : t = 2 ^ k) : 1 < k := by
  by_contra! hk
  interval_cases k <;> norm_num at h <;> omega

private theorem sum_eq_one (a b : F₂) :
    ¬ (a = 1 ∧ b = 1) → (a + b = 1 ↔ a = 1 ∨ b = 1) := by
  revert a b
  decide

private theorem B_support (n : ℕ) (hn : 3 < n) :
    coeff n B = 1 ↔ ∃ k : ℕ, 1 < k ∧ (n + 1 = 2 ^ k ∨ n = 2 ^ k + 1) := by
  have hdis : ¬ (coeff n U = 1 ∧ coeff (n - 2) U = 1) := by
    rintro ⟨ha, hb⟩
    obtain ⟨i, hi⟩ := (U_support n).mp ha
    obtain ⟨j, hj⟩ := (U_support (n - 2)).mp hb
    have ha := four_dvd_two_pow (large_power (by omega) hi)
    have hb := four_dvd_two_pow (large_power (by omega) hj)
    rw [← hi] at ha
    rw [← hj] at hb
    omega
  rw [B_coeff n hn, sum_eq_one _ _ hdis, U_support, U_support]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, large_power (by omega) hk, Or.inl hk⟩
    · exact ⟨k, large_power (by omega) hk, Or.inr (by omega)⟩
  · rintro ⟨k, _, hk | hk⟩
    · exact Or.inl ⟨k, hk⟩
    · exact Or.inr ⟨k, by omega⟩

private theorem row_from_source (A : PowerSeries ℤ)
    (hA : OMA.S_oeis_a397591.IsA397591 A) (n : ℕ) (hn : 0 < n) :
    row (1 - A) n = 0 := by
  have h := hA.2 (n + 1) (by omega)
  rw [row, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simpa only [geom, coeff_mk, Nat.add_sub_cancel, mul_comm] using h

theorem parity (A : PowerSeries ℤ) (hA : OMA.S_oeis_a397591.IsA397591 A) (n : ℕ)
    (hn : 3 < n) :
    Odd (coeff n A) ↔ ∃ k : ℕ, 1 < k ∧ (n + 1 = 2 ^ k ∨ n = 2 ^ k + 1) := by
  let F : PowerSeries ℤ := 1 - A
  let f := Int.castRingHom F₂
  have hF : constantCoeff F = 1 := by simp [F, hA.1]
  have hres (i : ℕ) (hi : 0 < i) : residual F i = 0 := by
    have h := (row_eq F i).symm.trans (row_from_source A hA i hi)
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have hf : F.map f = B := by
    apply residual_unique _ B_const _ B_residual
    · rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hF, map_one]
    · intro i hi
      rw [residual_map, hres i hi, map_zero]
  have hcoeff := congrArg (coeff n) hf
  simp only [F, coeff_map, map_sub, coeff_one, if_neg (by omega : n ≠ 0), map_zero,
    zero_sub, CharTwo.neg_eq, f] at hcoeff
  change ((coeff n A : ℤ) : F₂) = coeff n B at hcoeff
  rw [← ZMod.intCast_eq_one_iff_odd, hcoeff]
  exact B_support n hn

end

end Proof_S_oeis_a397591

theorem OMA.solution : type_of% @OMA.S_oeis_a397591.main := by
  exact Proof_S_oeis_a397591.parity
