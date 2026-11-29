import OMAStatements.S_oeis_a123348

namespace OMA.A123348Proof

open OMA.S_oeis_a123348 PowerSeries

/-! ### The Binet formula -/

theorem binet_rec (n : ℕ) : binet (n+2) = 4*binet (n+1) + 2*binet n := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hα : (2 + Real.sqrt 6)^(n+2) = 4*(2+Real.sqrt 6)^(n+1) + 2*(2+Real.sqrt 6)^n := by
    linear_combination (2+Real.sqrt 6)^n * h6
  have hβ : (2 - Real.sqrt 6)^(n+2) = 4*(2-Real.sqrt 6)^(n+1) + 2*(2-Real.sqrt 6)^n := by
    linear_combination (2-Real.sqrt 6)^n * h6
  unfold binet
  rw [hα, hβ]
  ring

theorem a_binet : ∀ n, (a n : ℝ) = binet n
  | 0 => by simp [a, binet]
  | 1 => by
    have : Real.sqrt 6 ≠ 0 := by positivity
    simp only [a, binet, pow_one, Nat.cast_ofNat]
    field_simp
    ring
  | n+2 => by
    rw [binet_rec, ← a_binet n, ← a_binet (n+1)]
    show ((4*a (n+1) + 2*a n : ℕ) : ℝ) = _
    push_cast
    ring

/-! ### Congruences modulo powers of `X` -/

theorem inv_cong {m : ℕ} {u v : Series} (h : X^m ∣ u - v) : X^m ∣ u⁻¹ - v⁻¹ := by
  rcases m with _ | m
  · simp
  have h0 : constantCoeff u = constantCoeff v := by
    have := X_pow_dvd_iff.mp h 0 (Nat.succ_pos _)
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply] at this
    exact sub_eq_zero.mp this
  by_cases hz : constantCoeff u = 0
  · rw [PowerSeries.inv_eq_zero.mpr hz, PowerSeries.inv_eq_zero.mpr (h0 ▸ hz), sub_self]
    exact dvd_zero _
  · have h1 := PowerSeries.mul_inv_cancel u hz
    have h2 := PowerSeries.mul_inv_cancel v (h0 ▸ hz)
    have e : u⁻¹ - v⁻¹ = -(u⁻¹ * v⁻¹) * (u - v) := by
      linear_combination v⁻¹ * h1 - u⁻¹ * h2
    rw [e]
    exact Dvd.dvd.mul_left h _

theorem cong_add_left {m : ℕ} {u v : Series} (c : Series) (h : X^m ∣ u - v) :
    X^m ∣ (c + u) - (c + v) := by
  rwa [add_sub_add_left_eq_sub]

theorem cong_sub_left {m : ℕ} {u v : Series} (c : Series) (h : X^m ∣ u - v) :
    X^m ∣ (c - u) - (c - v) := by
  rw [sub_sub_sub_cancel_left]
  exact dvd_sub_comm.mp h

theorem cong_X_mul {m : ℕ} {u v : Series} (c e : Series) (h : X^m ∣ u - v) :
    X^(m+1) ∣ c*X*e*u - c*X*e*v := by
  obtain ⟨w, hw⟩ := h
  exact ⟨c*e*w, by rw [pow_succ]; linear_combination (c*X*e)*hw⟩

theorem level_cong (k : ℕ) {m : ℕ} {y y' : Series} (h : X^m ∣ y - y') :
    X^(m+2) ∣ level k y - level k y' := by
  have hb := cong_add_left (4*X*C ((4:ℚ)^k)) (inv_cong h)
  have hc := cong_sub_left (2*C ((4:ℚ)^k)) (cong_X_mul 8 (C ((16:ℚ)^k)) (inv_cong hb))
  have hd := cong_add_left 1 (inv_cong hc)
  have he := cong_sub_left (2*X*C ((4:ℚ)^k)) (inv_cong hd)
  have hf := cong_sub_left (C ((4:ℚ)^k)) (cong_X_mul 2 (C ((16:ℚ)^k)) (inv_cong he))
  exact cong_sub_left 1 (inv_cong hf)

theorem headGF_cong {m : ℕ} {z z' : Series} (h : X^m ∣ z - z') :
    X^m ∣ headGF z - headGF z' := by
  unfold headGF
  rw [sub_sub_sub_cancel_right]
  exact inv_cong (cong_sub_left 1 h)

theorem coeff_eq_of_dvd {m n : ℕ} {u v : Series} (h : X^m ∣ u - v) (hn : n < m) :
    coeff n u = coeff n v := by
  have := X_pow_dvd_iff.mp h n hn
  rwa [map_sub, sub_eq_zero] at this

/-! ### Computations in the fraction field -/

abbrev K := FractionRing Series

noncomputable abbrev ι : Series →+* K := algebraMap Series K

instance charZeroK : CharZero K :=
  (RingHom.charZero_iff (algebraMap ℚ K).injective).mp inferInstance

theorem ι_inj : Function.Injective ι := IsFractionRing.injective Series K

theorem ι_inv (u : Series) (h : constantCoeff u ≠ 0) : ι u⁻¹ = (ι u)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, PowerSeries.mul_inv_cancel u h, map_one])

theorem ι_ne (u : Series) (v : K) (hv : ι u = v) (h : constantCoeff u ≠ 0) : v ≠ 0 := by
  rw [← hv]
  intro h'
  apply h
  rw [(map_eq_zero_iff ι ι_inj).mp h', map_zero]

theorem ι_C (r : ℚ) : ι (C r) = (r : K) := eq_ratCast (ι.comp C) r

theorem ι_exactTail (j : ℕ) : ι (exactTail j) =
    (1+2*ι X)*(1-4*(ι X)^2)⁻¹ + (ι X-1)*((4:K)^j)⁻¹*(1-(ι X)^2)⁻¹ := by
  simp only [exactTail, map_add, map_mul, map_sub, map_one, map_ofNat, ι_C]
  rw [ι_inv (1 - 4*X^2) (by simp), ι_inv (1 - X^2) (by simp)]
  simp only [map_sub, map_one, map_mul, map_pow, map_ofNat]
  push_cast
  ring

theorem cc_exactTail (j : ℕ) : constantCoeff (exactTail (j+1)) ≠ 0 := by
  have e : constantCoeff (exactTail (j+1)) = 1 - ((4:ℚ)^(j+1))⁻¹ := by
    simp [exactTail]; ring
  rw [e]
  have h : (1:ℚ) < 4^(j+1) := one_lt_pow₀ (by norm_num) (by omega)
  exact sub_ne_zero.mpr (ne_of_gt (inv_lt_one_of_one_lt₀ h))

theorem field_id (x T : K) (hT : T ≠ 0) (h1 : 1 - 2*x ≠ 0) (h2 : 1 + x ≠ 0)
    (h3 : 1 + 2*x ≠ 0) (h4 : 1 - x ≠ 0)
    (hN : 4*T-1 + (4*T+2)*x ≠ 0) (hP : 1 + (4*T-2)*x + 4*T*x^2 ≠ 0)
    (hD : 2*T+1 + (2*T-2)*x ≠ 0) (hE : -1 + (2*T+2)*x + 2*T*x^2 ≠ 0) :
    (1+2*x)*(1-4*x^2)⁻¹ + (x-1)*T⁻¹*(1-x^2)⁻¹ =
    1 - (T - 2*x*T^2*(2*x*T - (1 + (2*T - 8*x*T^2*(4*x*T +
      ((1+2*x)*(1-4*x^2)⁻¹ + (x-1)*(4*T)⁻¹*(1-x^2)⁻¹)⁻¹)⁻¹)⁻¹)⁻¹)⁻¹)⁻¹ := by
  have hA : 1 - 4*x^2 = (1-2*x)*(1+2*x) := by ring
  have hB : 1 - x^2 = (1-x)*(1+x) := by ring
  generalize hNd : 4*T-1 + (4*T+2)*x = N at hN
  generalize hPd : 1 + (4*T-2)*x + 4*T*x^2 = P at hP
  generalize hDd : 2*T+1 + (2*T-2)*x = D at hD
  generalize hEd : -1 + (2*T+2)*x + 2*T*x^2 = E at hE
  generalize hGd : (1-2*x)*(1+x) = G
  have hG : G ≠ 0 := by rw [← hGd]; exact mul_ne_zero h1 h2
  have eY : (1+2*x)*(1-4*x^2)⁻¹ + (x-1)*(4*T)⁻¹*(1-x^2)⁻¹ = N / (4*T*G) := by
    rw [hA, hB, ← hNd, ← hGd]; field_simp; ring
  rw [eY, inv_div]
  have e1 : 4*x*T + 4*T*G / N = 4*T*P / N := by
    field_simp; rw [← hNd, ← hPd, ← hGd]; ring
  rw [e1, inv_div]
  have e2 : 2*T - 8*x*T^2*(N / (4*T*P)) = 2*T*G / P := by
    field_simp; rw [← hNd, ← hPd, ← hGd]; ring
  rw [e2, inv_div]
  have e3 : 1 + P / (2*T*G) = D / (2*T*G) := by
    field_simp; rw [← hDd, ← hPd, ← hGd]; ring
  rw [e3, inv_div]
  have e4 : 2*x*T - 2*T*G / D = 2*T*E / D := by
    field_simp; rw [← hDd, ← hEd, ← hGd]; ring
  rw [e4, inv_div]
  have e5 : T - 2*x*T^2*(D / (2*T*E)) = -(T*G) / E := by
    field_simp; rw [← hDd, ← hEd, ← hGd]; ring
  rw [e5, inv_div, hA, hB]
  have e6 : (1+2*x)*((1-2*x)*(1+2*x))⁻¹ + (x-1)*T⁻¹*((1-x)*(1+x))⁻¹ = (T*G + E) / (T*G) := by
    rw [← hEd, ← hGd]; field_simp; ring
  rw [e6]
  field_simp
  ring

theorem level_eq (k : ℕ) (y : Series) : level k y =
    1 - (C ((4:ℚ)^k) - 2*X*C ((16:ℚ)^k) * (2*X*C ((4:ℚ)^k) - (1 + (2*C ((4:ℚ)^k) -
      8*X*C ((16:ℚ)^k) * (4*X*C ((4:ℚ)^k) + y⁻¹)⁻¹)⁻¹)⁻¹)⁻¹)⁻¹ := rfl

theorem exactTail_level (k : ℕ) : exactTail k = level k (exactTail (k+1)) := by
  have hpos : (0:ℚ) < 4^k := by positivity
  have hone : (1:ℚ) ≤ 4^k := one_le_pow₀ (by norm_num)
  have hT : (4:K)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  have h1 : 1 - 2*ι X ≠ 0 := ι_ne (1 - 2*X) _ (by simp only [map_sub, map_one, map_mul, map_ofNat]) (by simp)
  have h2 : 1 + ι X ≠ 0 := ι_ne (1 + X) _ (by simp only [map_add, map_one]) (by simp)
  have h3 : 1 + 2*ι X ≠ 0 := ι_ne (1 + 2*X) _ (by simp only [map_add, map_one, map_mul, map_ofNat]) (by simp)
  have h4 : 1 - ι X ≠ 0 := ι_ne (1 - X) _ (by simp only [map_sub, map_one]) (by simp)
  have hN : 4*(4:K)^k-1 + (4*(4:K)^k+2)*ι X ≠ 0 :=
    ι_ne (4*C ((4:ℚ)^k)-1 + (4*C ((4:ℚ)^k)+2)*X) _
      (by simp only [map_add, map_sub, map_one, map_mul, map_ofNat, ι_C]; push_cast; try ring)
      (by
        have e : constantCoeff (4*C ((4:ℚ)^k)-1 + (4*C ((4:ℚ)^k)+2)*X) = 4*4^k - 1 := by
          simp [map_ofNat constantCoeff 4]
        rw [e]; exact (by linarith : (0:ℚ) < 4*4^k - 1).ne')
  have hP : 1 + (4*(4:K)^k-2)*ι X + 4*(4:K)^k*(ι X)^2 ≠ 0 :=
    ι_ne (1 + (4*C ((4:ℚ)^k)-2)*X + 4*C ((4:ℚ)^k)*X^2) _
      (by simp only [map_add, map_sub, map_one, map_mul, map_pow, map_ofNat])
      (by simp)
  have hD : 2*(4:K)^k+1 + (2*(4:K)^k-2)*ι X ≠ 0 :=
    ι_ne (2*C ((4:ℚ)^k)+1 + (2*C ((4:ℚ)^k)-2)*X) _
      (by simp only [map_add, map_sub, map_one, map_mul, map_ofNat, ι_C]; push_cast; try ring)
      (by
        have e : constantCoeff (2*C ((4:ℚ)^k)+1 + (2*C ((4:ℚ)^k)-2)*X) = 2*4^k + 1 := by
          simp [map_ofNat constantCoeff 2]
        rw [e]; positivity)
  have hE : -1 + (2*(4:K)^k+2)*ι X + 2*(4:K)^k*(ι X)^2 ≠ 0 :=
    ι_ne (-1 + (2*C ((4:ℚ)^k)+2)*X + 2*C ((4:ℚ)^k)*X^2) _
      (by simp only [map_add, map_neg, map_one, map_mul, map_pow, map_ofNat])
      (by simp)
  have hy0 := cc_exactTail k
  apply ι_inj
  rw [level_eq]
  set y := exactTail (k+1) with hy_def
  set t : Series := C ((4:ℚ)^k) with ht
  set s : Series := C ((16:ℚ)^k) with hs
  set b := 4*X*t + y⁻¹ with hb
  set c := 2*t - 8*X*s*b⁻¹ with hc
  set d := 1 + c⁻¹ with hd
  set e := 2*X*t - d⁻¹ with he
  set f := t - 2*X*s*e⁻¹ with hf
  have hb0 : constantCoeff b ≠ 0 := by rw [hb]; simpa using hy0
  have hc0 : constantCoeff c = 2*4^k := by rw [hc, ht]; simp [map_ofNat constantCoeff 2]
  have hd0 : constantCoeff d = 1 + (2*4^k)⁻¹ := by
    rw [hd, map_add, map_one, constantCoeff_inv, hc0]
  have he0 : constantCoeff e = -(1 + (2*4^k)⁻¹)⁻¹ := by
    rw [he, map_sub, constantCoeff_inv, hd0]; simp
  have hf0 : constantCoeff f = 4^k := by rw [hf, ht]; simp
  have hιt : ι t = (4:K)^k := by rw [ht, ι_C]; push_cast; rfl
  have hιs : ι s = ((4:K)^k)^2 := by
    rw [hs, ι_C]; push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hιy : ι y = (1+2*ι X)*(1-4*(ι X)^2)⁻¹ + (ι X-1)*(4*(4:K)^k)⁻¹*(1-(ι X)^2)⁻¹ := by
    rw [hy_def, ι_exactTail, pow_succ' (4:K) k]
  have hιb : ι b = 4*ι X*(4:K)^k + (ι y)⁻¹ := by
    rw [hb]; simp only [map_add, map_mul, map_ofNat, hιt]; rw [ι_inv y hy0]
  have hιc : ι c = 2*(4:K)^k - 8*ι X*((4:K)^k)^2*(ι b)⁻¹ := by
    rw [hc]; simp only [map_sub, map_mul, map_ofNat, hιt, hιs]; rw [ι_inv b hb0]
  have hιd : ι d = 1 + (ι c)⁻¹ := by
    rw [hd]; simp only [map_add, map_one]; rw [ι_inv c (by rw [hc0]; positivity)]
  have hιe : ι e = 2*ι X*(4:K)^k - (ι d)⁻¹ := by
    rw [he]; simp only [map_sub, map_mul, map_ofNat, hιt]; rw [ι_inv d (by rw [hd0]; positivity)]
  have hιf : ι f = (4:K)^k - 2*ι X*((4:K)^k)^2*(ι e)⁻¹ := by
    rw [hf]; simp only [map_sub, map_mul, map_ofNat, hιt, hιs]
    rw [ι_inv e (by rw [he0]; exact neg_ne_zero.mpr (inv_ne_zero (by positivity)))]
  rw [map_sub, map_one, ι_inv f (by rw [hf0]; positivity), hιf, hιe, hιd, hιc, hιb, hιy,
    ι_exactTail]
  exact field_id (ι X) ((4:K)^k) hT h1 h2 h3 h4 hN hP hD hE

/-! ### Generating function -/

theorem series_mul : series * (1 - 4*X - 2*X^2) = 3*X := by
  have e : series * (1 - 4*X - 2*X^2) = series - C 4 * (X * series) - C 2 * (X^2 * series) := by
    simp only [map_ofNat]; ring
  have e3 : (3:Series)*X = C 3 * X := by simp only [map_ofNat]
  rw [e, e3]
  ext n
  rcases n with _ | _ | n <;> simp [series, a, coeff_X, coeff_X_pow_mul', coeff_succ_X_mul]

theorem series_eq : series = 3*X*(1-4*X-2*X^2)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp)).mpr series_mul

theorem field_id2 (x : K) (h1 : 1 - 2*x ≠ 0) (h2 : 1 + x ≠ 0) (h3 : 1 + 2*x ≠ 0)
    (h4 : 1 - x ≠ 0) (h5 : 1 - 4*x - 2*x^2 ≠ 0) :
    (1 - ((1+2*x)*(1-4*x^2)⁻¹ + (x-1)*(1-x^2)⁻¹))⁻¹ - 1 = 3*x*(1-4*x-2*x^2)⁻¹ := by
  have hA : (1:K)-4*x^2 = (1-2*x)*(1+2*x) := by ring
  have hB : (1:K)-x^2 = (1-x)*(1+x) := by ring
  generalize hMd : 1 - 4*x - 2*x^2 = M at h5 ⊢
  generalize hGd : (1-2*x)*(1+x) = G
  have hG : G ≠ 0 := by rw [← hGd]; exact mul_ne_zero h1 h2
  have e : 1 - ((1+2*x)*(1-4*x^2)⁻¹ + (x-1)*(1-x^2)⁻¹) = M / G := by
    rw [hA, hB, ← hMd, ← hGd]
    field_simp; ring
  rw [e, inv_div]
  field_simp
  rw [← hMd, ← hGd]
  ring

theorem headGF_exact : headGF (exactTail 0) = series := by
  rw [series_eq]
  apply ι_inj
  have h0 : constantCoeff (1 - exactTail 0) ≠ 0 := by simp [exactTail]
  simp only [headGF, map_sub, map_one]
  rw [ι_inv _ h0]
  simp only [map_sub, map_one, map_mul, map_ofNat, ι_exactTail]
  rw [ι_inv (1 - 4*X - 2*X^2) (by simp)]
  simp only [map_sub, map_one, map_mul, map_pow, map_ofNat, pow_zero, inv_one, mul_one]
  exact field_id2 (ι X)
    (ι_ne (1 - 2*X) _ (by simp only [map_sub, map_one, map_mul, map_ofNat]) (by simp))
    (ι_ne (1 + X) _ (by simp only [map_add, map_one]) (by simp))
    (ι_ne (1 + 2*X) _ (by simp only [map_add, map_one, map_mul, map_ofNat]) (by simp))
    (ι_ne (1 - X) _ (by simp only [map_sub, map_one]) (by simp))
    (ι_ne (1 - 4*X - 2*X^2) _ (by simp only [map_sub, map_one, map_mul, map_pow, map_ofNat])
      (by simp))

/-! ### Stabilisation and uniqueness -/

theorem tail_cong (y : Series) : ∀ depth k, X^(2*depth) ∣ tail y depth k - exactTail k
  | 0, k => by simp
  | d+1, k => by
    rw [show 2*(d+1) = 2*d+2 by ring, exactTail_level k]
    exact level_cong k (tail_cong y d (k+1))

theorem Q_cong (Q : ℕ → Series) (hQ : ∀ k, Q k = level k (Q (k+1))) :
    ∀ m k, X^(2*m) ∣ Q k - exactTail k
  | 0, k => by simp
  | m+1, k => by
    rw [hQ k, exactTail_level k, show 2*(m+1) = 2*m+2 by ring]
    exact level_cong k (Q_cong Q hQ m (k+1))

end OMA.A123348Proof

open OMA.A123348Proof OMA.S_oeis_a123348 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a123348.main := by
  unfold Statement
  refine ⟨a_binet, exactTail_level, headGF_exact, series_eq, ?_, ?_, ?_⟩
  · intro y _ k n depth hn
    exact coeff_eq_of_dvd (tail_cong y depth k) hn
  · intro Q _ hQ
    funext k
    ext n
    exact coeff_eq_of_dvd (Q_cong Q hQ (n+1) k) (by omega)
  · intro y _ n depth hn
    rw [coeff_eq_of_dvd (headGF_cong (tail_cong y depth 0)) hn, headGF_exact, series, coeff_mk]
