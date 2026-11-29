import OMAStatements.S_mo_168372
import Mathlib

/-!
Disproof of the implication of MathOverflow 168372.

The counterexample is `G y = y^16 * (1 + y^64)/2 * E y`, where
`E y = 1 + 1/4 * hb (27 y - 3) + 1/4 * hb (81 y - 3) - 7/25 * hb (729 y - 3)` and `hb t` is the
C^1 bump `(1 - t^2)^2` on `[-1, 1]`, zero outside. So `E` is 1 except for bumps of height 1/4
around 1/9 and 1/27 and a dip of depth 7/25 around 1/243.

* Violation at `r = 1/3`, `m = 2`, `n = 3`: `E (1/243) = 18/25`, `E (1/9) = E (1/27) = 5/4`, and
  `18/25 * (1/2) * (1 + tiny) ≤ (5/4)^2 * (1/4)`.
* Hypothesis `G (r * s) > G r * G s` for `s = r^t`: the factor `(1 + y^64)/2` gives
  `(1 + (r s)^64)/2 - (1 + r^64)/2 * (1 + s^64)/2 = (1 - r^64) (1 - s^64) / 4`. For `r < 1/2` this
  is almost a factor 2, which beats `E r * E s / E (r s)` because `s = r` or `s ≤ r^2` excludes
  that `r` and `s` sit on the two bumps while `r s` sits in the dip. For `r ≥ 1/2` one has
  `E r = 1`, and `E (r s)` is compared with `E s` by a Lipschitz bound of `E` on a logarithmic
  scale against `1 - r^64 ≥ 25 (1 - r)` (if `r^64 > 1/10`), or crudely (if `r^64 ≤ 1/10`).
* `G` is strictly increasing by the same Lipschitz bound and the factor `y^16`.
-/

namespace OMA.P168372

/-- The square of the positive part: a C^1 function that vanishes on the negative half line. -/
noncomputable def psq (x : ℝ) : ℝ := (max 0 x) ^ 2

/-- Clamping to the interval from -1 to 1. -/
noncomputable def cl (t : ℝ) : ℝ := max (-1) (min 1 t)

/-- The bump `(1 - t^2)^2` for `|t| ≤ 1`, zero outside. -/
noncomputable def hb (t : ℝ) : ℝ := psq (1 - t ^ 2)

/-- The modulating factor: bumps of height 1/4 around 1/9 and 1/27, a dip of depth 7/25 around
1/243, equal to 1 elsewhere. -/
noncomputable def E (y : ℝ) : ℝ :=
  1 + 1 / 4 * hb (27 * y - 3) + 1 / 4 * hb (81 * y - 3) - 7 / 25 * hb (729 * y - 3)

/-- The counterexample. -/
noncomputable def G (y : ℝ) : ℝ := y ^ 16 * ((1 + y ^ 64) / 2) * E y

/-! ### The function `psq` is C^1 -/

theorem psq_hasDerivAt (x : ℝ) : HasDerivAt psq (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have h1 : psq =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds h] with y hy
      have hy' : y ≤ 0 := le_of_lt hy
      simp [psq, max_eq_left hy']
    rw [max_eq_left h.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h1
  · subst h
    simp only [max_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ => psq (0 + h) - psq 0 - h • (0 : ℝ)) =O[nhds 0] fun h : ℝ => h ^ 2 := by
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with h
      simp only [psq, zero_add, max_self, smul_zero, sub_zero]
      have e0 : max 0 h ^ 2 - (0 : ℝ) ^ 2 = max 0 h ^ 2 := by ring
      rw [e0]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (max 0 h)),
        abs_of_nonneg (sq_nonneg h), one_mul]
      rcases le_total 0 h with hh | hh
      · rw [max_eq_right hh]
      · rw [max_eq_left hh]
        have := sq_nonneg h
        linarith
    exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_id (by norm_num))
  · have h1 : psq =ᶠ[nhds x] fun y => y ^ 2 := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      have hy' : 0 ≤ y := le_of_lt hy
      simp [psq, max_eq_right hy']
    rw [max_eq_right h.le]
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    exact h2.congr_of_eventuallyEq h1

theorem psq_contDiff : ContDiff ℝ 1 psq := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (psq_hasDerivAt x).differentiableAt, ?_⟩
  have h : deriv psq = fun x => 2 * max 0 x := funext fun x => (psq_hasDerivAt x).deriv
  rw [h]
  exact continuous_const.mul (continuous_const.max continuous_id)

/-! ### Elementary properties of the bump -/

theorem cl_le (t : ℝ) : cl t ≤ 1 := by
  unfold cl; exact max_le (by norm_num) (min_le_left _ _)

theorem cl_ge (t : ℝ) : -1 ≤ cl t := by
  unfold cl; exact le_max_left _ _

theorem cl_mono {a b : ℝ} (h : b ≤ a) : cl b ≤ cl a := by
  unfold cl; exact max_le_max le_rfl (min_le_min le_rfl h)

theorem cl_sub_le {a b : ℝ} (h : b ≤ a) : cl a - cl b ≤ a - b := by
  simp only [cl, max_def, min_def]
  split_ifs <;> linarith

theorem cl_of_ge {a : ℝ} (h : 1 ≤ a) : cl a = 1 := by
  simp only [cl, max_def, min_def]
  split_ifs <;> linarith

theorem le_cl {b : ℝ} (h : b ≤ 1) : b ≤ cl b := by
  simp only [cl, max_def, min_def]
  split_ifs <;> linarith

theorem hb_eq (t : ℝ) : hb t = (1 - cl t ^ 2) ^ 2 := by
  unfold hb psq
  rcases le_total t (-1) with h | h
  · have h1 : cl t = -1 := by
      simp only [cl, max_def, min_def]
      split_ifs <;> linarith
    have h2 : 1 - t ^ 2 ≤ 0 := by nlinarith
    rw [h1, max_eq_left h2]; norm_num
  · rcases le_total t 1 with h' | h'
    · have h1 : cl t = t := by
        simp only [cl, max_def, min_def]
        split_ifs <;> linarith
      have h2 : 0 ≤ 1 - t ^ 2 := by nlinarith
      rw [h1, max_eq_right h2]
    · have h1 : cl t = 1 := cl_of_ge h'
      have h2 : 1 - t ^ 2 ≤ 0 := by nlinarith
      rw [h1, max_eq_left h2]; norm_num

theorem hb_nonneg (t : ℝ) : 0 ≤ hb t := by
  unfold hb psq; positivity

theorem hb_le_one (t : ℝ) : hb t ≤ 1 := by
  rw [hb_eq]
  have h1 := cl_le t
  have h2 := cl_ge t
  have h3 : 0 ≤ 1 - cl t ^ 2 := by nlinarith
  have h4 : 1 - cl t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cl t)]
  nlinarith

theorem hb_zero_of_ge {t : ℝ} (h : 1 ≤ t) : hb t = 0 := by
  rw [hb_eq, cl_of_ge h]; norm_num

theorem hb_zero_of_le {t : ℝ} (h : t ≤ -1) : hb t = 0 := by
  have h1 : cl t = -1 := by
    simp only [cl, max_def, min_def]
    split_ifs <;> linarith
  rw [hb_eq, h1]; norm_num

theorem hb_zero : hb 0 = 1 := by
  have h1 : cl 0 = 0 := by
    simp only [cl, max_def, min_def]
    split_ifs <;> linarith
  rw [hb_eq, h1]; norm_num

theorem poly_aux {c d : ℝ} (hc : c ≤ 1) (hd : d ≤ 1) (hc' : -1 ≤ c) (hd' : -1 ≤ d) :
    (c + d) * (2 - c ^ 2 - d ^ 2) ≤ 2 := by
  rcases le_or_gt 0 (c + d) with hs | hs
  · nlinarith [mul_nonneg hs (sq_nonneg (c - d)), sq_nonneg (c + d - 1),
      mul_nonneg hs (sq_nonneg (c + d - 1))]
  · have q : 0 ≤ 2 - c ^ 2 - d ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -(c + d)) q]

theorem hb_lip (a b : ℝ) : |hb a - hb b| ≤ 2 * |cl a - cl b| := by
  rw [hb_eq, hb_eq]
  have ha1 := cl_le a
  have ha2 := cl_ge a
  have hb1 := cl_le b
  have hb2 := cl_ge b
  generalize cl a = c at *
  generalize cl b = d at *
  have e : (1 - c ^ 2) ^ 2 - (1 - d ^ 2) ^ 2 = (d - c) * ((c + d) * (2 - c ^ 2 - d ^ 2)) := by
    ring
  have h1 : (c + d) * (2 - c ^ 2 - d ^ 2) ≤ 2 := poly_aux ha1 hb1 ha2 hb2
  have h2 : -2 ≤ (c + d) * (2 - c ^ 2 - d ^ 2) := by
    have h := poly_aux (c := -c) (d := -d) (by linarith) (by linarith) (by linarith)
      (by linarith)
    have e' : (-c + -d) * (2 - (-c) ^ 2 - (-d) ^ 2) = -((c + d) * (2 - c ^ 2 - d ^ 2)) := by
      ring
    rw [e'] at h
    linarith
  rw [e, abs_mul, abs_sub_comm d c, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨h2, h1⟩) (abs_nonneg _)

/-- Each feature is Lipschitz on a logarithmic scale. -/
theorem feature_lip (K : ℝ) (y y' : ℝ) (hy' : 0 < y') (h : y' ≤ y) :
    (0 ≤ K) → y * |hb (K * y - 3) - hb (K * y' - 3)| ≤ 8 * (y - y') := by
  intro hK
  have hy : 0 < y := lt_of_lt_of_le hy' h
  have hab : K * y' - 3 ≤ K * y - 3 := by nlinarith
  have h1 := hb_lip (K * y - 3) (K * y' - 3)
  have h2 : cl (K * y' - 3) ≤ cl (K * y - 3) := cl_mono hab
  rw [abs_of_nonneg (sub_nonneg.mpr h2)] at h1
  have h3 : y * (cl (K * y - 3) - cl (K * y' - 3)) ≤ 4 * (y - y') := by
    rcases le_or_gt (K * y - 3) 1 with ha | ha
    · have h4 := cl_sub_le hab
      have h5 : y * (cl (K * y - 3) - cl (K * y' - 3)) ≤ y * (K * y - 3 - (K * y' - 3)) :=
        mul_le_mul_of_nonneg_left h4 hy.le
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ha)]
    · rw [cl_of_ge ha.le]
      rcases le_or_gt 1 (K * y' - 3) with hb' | hb'
      · rw [cl_of_ge hb']; linarith
      · have h4 := le_cl hb'.le
        have h5 : y * (1 - cl (K * y' - 3)) ≤ y * (1 - (K * y' - 3)) :=
          mul_le_mul_of_nonneg_left (by linarith) hy.le
        nlinarith [mul_pos hy' (sub_pos.mpr ha)]
  calc y * |hb (K * y - 3) - hb (K * y' - 3)|
      ≤ y * (2 * (cl (K * y - 3) - cl (K * y' - 3))) := mul_le_mul_of_nonneg_left h1 hy.le
    _ ≤ 8 * (y - y') := by linarith

/-! ### Properties of the factor `E` -/

theorem E_lb (y : ℝ) : 18 / 25 ≤ E y := by
  unfold E
  linarith [hb_nonneg (27 * y - 3), hb_nonneg (81 * y - 3), hb_le_one (729 * y - 3)]

theorem E_ub (y : ℝ) : E y ≤ 5 / 4 := by
  unfold E
  rcases le_or_gt y (2 / 27) with h | h
  · have h1 : hb (27 * y - 3) = 0 := hb_zero_of_le (by linarith)
    rw [h1]
    linarith [hb_le_one (81 * y - 3), hb_nonneg (729 * y - 3)]
  · have h1 : hb (81 * y - 3) = 0 := hb_zero_of_ge (by linarith)
    rw [h1]
    linarith [hb_le_one (27 * y - 3), hb_nonneg (729 * y - 3)]

theorem E_ge_one (y : ℝ) (h : y ≤ 2 / 729 ∨ 4 / 729 ≤ y) : 1 ≤ E y := by
  unfold E
  have h1 : hb (729 * y - 3) = 0 := by
    rcases h with h | h
    · exact hb_zero_of_le (by linarith)
    · exact hb_zero_of_ge (by linarith)
  rw [h1]
  linarith [hb_nonneg (27 * y - 3), hb_nonneg (81 * y - 3)]

theorem E_le_one (y : ℝ) (h : y ≤ 2 / 81 ∨ (4 / 81 ≤ y ∧ y ≤ 2 / 27) ∨ 4 / 27 ≤ y) :
    E y ≤ 1 := by
  unfold E
  have h1 : hb (27 * y - 3) = 0 := by
    rcases h with h | h | h
    · exact hb_zero_of_le (by linarith)
    · exact hb_zero_of_le (by linarith)
    · exact hb_zero_of_ge (by linarith)
  have h2 : hb (81 * y - 3) = 0 := by
    rcases h with h | h | h
    · exact hb_zero_of_le (by linarith)
    · exact hb_zero_of_ge (by linarith)
    · exact hb_zero_of_ge (by linarith)
  rw [h1, h2]
  linarith [hb_nonneg (729 * y - 3)]

theorem E_eq_one (y : ℝ) (h : 4 / 27 ≤ y) : E y = 1 := by
  unfold E
  rw [hb_zero_of_ge (by linarith : (1 : ℝ) ≤ 27 * y - 3),
    hb_zero_of_ge (by linarith : (1 : ℝ) ≤ 81 * y - 3),
    hb_zero_of_ge (by linarith : (1 : ℝ) ≤ 729 * y - 3)]
  norm_num

theorem E_lip (y y' : ℝ) (hy' : 0 < y') (h : y' ≤ y) :
    y * |E y - E y'| ≤ 156 / 25 * (y - y') := by
  have hy : 0 < y := lt_of_lt_of_le hy' h
  have h2 := feature_lip 27 y y' hy' h (by norm_num)
  have h3 := feature_lip 81 y y' hy' h (by norm_num)
  have h5 := feature_lip 729 y y' hy' h (by norm_num)
  have e : E y - E y' = 1 / 4 * (hb (27 * y - 3) - hb (27 * y' - 3))
      + 1 / 4 * (hb (81 * y - 3) - hb (81 * y' - 3))
      - 7 / 25 * (hb (729 * y - 3) - hb (729 * y' - 3)) := by
    unfold E; ring
  have h6 : |E y - E y'| ≤ 1 / 4 * |hb (27 * y - 3) - hb (27 * y' - 3)|
      + 1 / 4 * |hb (81 * y - 3) - hb (81 * y' - 3)|
      + 7 / 25 * |hb (729 * y - 3) - hb (729 * y' - 3)| := by
    rw [e]
    generalize hb (27 * y - 3) - hb (27 * y' - 3) = p
    generalize hb (81 * y - 3) - hb (81 * y' - 3) = q
    generalize hb (729 * y - 3) - hb (729 * y' - 3) = w
    rw [abs_le]
    constructor
    · linarith [neg_abs_le p, neg_abs_le q, le_abs_self w]
    · linarith [le_abs_self p, le_abs_self q, neg_abs_le w]
  have h7 := mul_le_mul_of_nonneg_left h6 hy.le
  linarith

/-! ### The hypothesis of the question holds for `G` -/

theorem lt_of_sq_lt {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (h : a ^ 2 < x ^ 2) : a < x := by
  by_contra hc
  have hc' : x ≤ a := not_lt.mp hc
  nlinarith [mul_le_mul hc' hc' hx ha]

theorem lt_of_sq_lt' {x a c : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hac : a ^ 2 ≤ c) (h : c < x ^ 2) :
    a < x :=
  lt_of_sq_lt hx ha (lt_of_le_of_lt hac h)

theorem near_factor (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (hA : 1 / 10 < r ^ 64) :
    25 * (1 - r) ≤ 1 - r ^ 64 := by
  have p32 : (316 / 1000 : ℝ) < r ^ 32 :=
    lt_of_sq_lt' (c := 1 / 10) (by positivity) (by norm_num) (by norm_num) (by
      have e : (r ^ 32) ^ 2 = r ^ 64 := by ring
      rw [e]; exact hA)
  have p16 : (562 / 1000 : ℝ) < r ^ 16 :=
    lt_of_sq_lt' (c := 316 / 1000) (by positivity) (by norm_num) (by norm_num) (by
      have e : (r ^ 16) ^ 2 = r ^ 32 := by ring
      rw [e]; exact p32)
  have p8 : (749 / 1000 : ℝ) < r ^ 8 :=
    lt_of_sq_lt' (c := 562 / 1000) (by positivity) (by norm_num) (by norm_num) (by
      have e : (r ^ 8) ^ 2 = r ^ 16 := by ring
      rw [e]; exact p16)
  have p4 : (865 / 1000 : ℝ) < r ^ 4 :=
    lt_of_sq_lt' (c := 749 / 1000) (by positivity) (by norm_num) (by norm_num) (by
      have e : (r ^ 4) ^ 2 = r ^ 8 := by ring
      rw [e]; exact p8)
  have p2 : (93 / 100 : ℝ) < r ^ 2 :=
    lt_of_sq_lt' (c := 865 / 1000) (by positivity) (by norm_num) (by norm_num) (by
      have e : (r ^ 2) ^ 2 = r ^ 4 := by ring
      rw [e]; exact p4)
  have p1 : (964 / 1000 : ℝ) < r :=
    lt_of_sq_lt' hr0.le (by norm_num) (by norm_num) p2
  have q32 := p32.le
  have q16 := p16.le
  have q8 := p8.le
  have q4 := p4.le
  have q2 := p2.le
  have q1 := p1.le
  have hP : (25 : ℝ) ≤ (1 + r) * (1 + r ^ 2) * (1 + r ^ 4) * (1 + r ^ 8) * (1 + r ^ 16)
      * (1 + r ^ 32) := by
    calc (25 : ℝ) ≤ (1 + 964 / 1000) * (1 + 93 / 100) * (1 + 865 / 1000)
          * (1 + 749 / 1000) * (1 + 562 / 1000) * (1 + 316 / 1000) := by norm_num
      _ ≤ _ := by gcongr
  have hd : 0 ≤ 1 - r := by linarith
  calc 25 * (1 - r) = (1 - r) * 25 := by ring
    _ ≤ (1 - r) * ((1 + r) * (1 + r ^ 2) * (1 + r ^ 4) * (1 + r ^ 8) * (1 + r ^ 16)
          * (1 + r ^ 32)) := mul_le_mul_of_nonneg_left hP hd
    _ = 1 - r ^ 64 := by ring

theorem near_abs (e e' A B δ : ℝ) (he : 18 / 25 ≤ e) (hdiff : e - e' ≤ 156 / 25 * δ)
    (hδ : 0 < δ) (hA : 25 * δ ≤ 1 - A) (hA0 : 0 < A) (hB0 : 0 < B)
    (hB2 : B ≤ 1 / 100) :
    e * ((1 + A) / 2) * ((1 + B) / 2) < e' * ((1 + A * B) / 2) := by
  have h1 : 18 / 25 * (25 * δ) * (99 / 100) ≤ e * (1 - A) * (1 - B) := by
    apply mul_le_mul (mul_le_mul he hA (by linarith) (by linarith)) (by linarith)
      (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hAB : A * B ≤ 1 / 100 := by nlinarith
  have hAB0 : 0 < A * B := mul_pos hA0 hB0
  have h2 : (e - e') * (1 + A * B) ≤ 156 / 25 * δ * (1 + 1 / 100) := by
    calc (e - e') * (1 + A * B)
        ≤ 156 / 25 * δ * (1 + A * B) := mul_le_mul_of_nonneg_right hdiff (by linarith)
      _ ≤ 156 / 25 * δ * (1 + 1 / 100) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have e1 : e' * ((1 + A * B) / 2) - e * ((1 + A) / 2) * ((1 + B) / 2)
      = (e * (1 - A) * (1 - B) - 2 * ((e - e') * (1 + A * B))) / 4 := by ring
  have h3 : 0 < e' * ((1 + A * B) / 2) - e * ((1 + A) / 2) * ((1 + B) / 2) := by
    rw [e1]; linarith
  linarith

theorem key (r s : ℝ) (hs0 : 0 < s) (hsr : s ≤ r) (hr1 : r < 1) (hcase : s = r ∨ s ≤ r ^ 2) :
    E r * E s * ((1 + r ^ 64) / 2) * ((1 + s ^ 64) / 2)
      < E (r * s) * ((1 + (r * s) ^ 64) / 2) := by
  have hr0 : 0 < r := lt_of_lt_of_le hs0 hsr
  have hs1 : s < 1 := lt_of_le_of_lt hsr hr1
  have hEr := E_lb r
  have hEs := E_lb s
  have hEz := E_lb (r * s)
  have hEr' := E_ub r
  have hEs' := E_ub s
  have hAdef : ∃ A, A = r ^ 64 := ⟨_, rfl⟩
  have hBdef : ∃ B, B = s ^ 64 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ := hAdef
  obtain ⟨B, hB⟩ := hBdef
  rw [mul_pow, ← hA, ← hB]
  have hA0 : 0 < A := by rw [hA]; exact pow_pos hr0 64
  have hB0 : 0 < B := by rw [hB]; exact pow_pos hs0 64
  have hA1 : A < 1 := by rw [hA]; exact pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hB1 : B < 1 := by rw [hB]; exact pow_lt_one₀ hs0.le hs1 (by norm_num)
  have hAB0 : 0 < A * B := mul_pos hA0 hB0
  have hsmall : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → x ^ 64 ≤ 1 / 100 := by
    intro x hx0 hx
    calc x ^ 64 ≤ (1 / 2 : ℝ) ^ 64 := pow_le_pow_left₀ hx0 hx.le 64
      _ ≤ 1 / 100 := by norm_num
  -- lower bound for the right side when only `E (r * s) ≥ 18/25` is used
  have hR : 18 / 25 * (1 / 2) ≤ E (r * s) * ((1 + A * B) / 2) :=
    mul_le_mul hEz (by linarith) (by norm_num) (by linarith)
  rcases le_or_gt (1 / 2) r with hr | hr
  · -- `r` is above all features
    have hEr1 : E r = 1 := E_eq_one r (by linarith)
    rw [hEr1, one_mul]
    rcases le_or_gt (1 / 2) s with hs | hs
    · have hEs1 : E s = 1 := E_eq_one s (by linarith)
      have hz : 4 / 27 ≤ r * s := by nlinarith
      rw [hEs1, E_eq_one _ hz]
      nlinarith [mul_pos (sub_pos.mpr hA1) (sub_pos.mpr hB1)]
    · have hB2 : B ≤ 1 / 100 := by rw [hB]; exact hsmall s hs0.le hs
      rcases le_or_gt A (1 / 10) with hA2 | hA2
      · have h1 : E s * ((1 + A) / 2) * ((1 + B) / 2)
            ≤ 5 / 4 * ((1 + 1 / 10) / 2) * ((1 + 1 / 100) / 2) := by gcongr
        linarith
      · -- `r` is close to 1: use the Lipschitz bound
        have h1A : 25 * (1 - r) ≤ 1 - A := by rw [hA]; exact near_factor r hr0 hr1 (by rw [← hA]; exact hA2)
        have hlip := E_lip s (r * s) (mul_pos hr0 hs0) (by nlinarith)
        have hdiff : E s - E (r * s) ≤ 156 / 25 * (1 - r) := by
          have h1 : s * (E s - E (r * s)) ≤ s * (156 / 25 * (1 - r)) := by
            calc s * (E s - E (r * s)) ≤ s * |E s - E (r * s)| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) hs0.le
              _ ≤ 156 / 25 * (s - r * s) := hlip
              _ = s * (156 / 25 * (1 - r)) := by ring
          exact le_of_mul_le_mul_left h1 hs0
        exact near_abs (E s) (E (r * s)) A B (1 - r) hEs hdiff (by linarith) h1A hA0 hB0 hB2
  · -- `r < 1/2`: the baseline is flat
    have hA2 : A ≤ 1 / 100 := by rw [hA]; exact hsmall r hr0.le hr
    have hB2 : B ≤ 1 / 100 := by rw [hB]; exact hsmall s hs0.le (lt_of_le_of_lt hsr hr)
    rcases hcase with hcase | hcase
    · have hEsr : E s = E r := by rw [hcase]
      by_cases h1 : E r ≤ 1
      · have h2 : E r * E s ≤ 1 := by rw [hEsr]; nlinarith
        have h3 : E r * E s * ((1 + A) / 2) * ((1 + B) / 2)
            ≤ 1 * ((1 + 1 / 100) / 2) * ((1 + 1 / 100) / 2) := by gcongr
        linarith
      · have h1' : 1 < E r := not_le.mp h1
        have hloc : (2 / 81 < r ∧ r < 4 / 81) ∨ (2 / 27 < r ∧ r < 4 / 27) := by
          rcases le_or_gt r (2 / 81) with q1 | q1
          · exact absurd (E_le_one r (Or.inl q1)) h1
          · rcases lt_or_ge r (4 / 81) with q2 | q2
            · exact Or.inl ⟨q1, q2⟩
            · rcases le_or_gt r (2 / 27) with q3 | q3
              · exact absurd (E_le_one r (Or.inr (Or.inl ⟨q2, q3⟩))) h1
              · rcases lt_or_ge r (4 / 27) with q4 | q4
                · exact Or.inr ⟨q3, q4⟩
                · exact absurd (E_le_one r (Or.inr (Or.inr q4))) h1
        have hz : 1 ≤ E (r * s) := by
          apply E_ge_one
          rw [hcase]
          rcases hloc with ⟨q1, q2⟩ | ⟨q1, q2⟩
          · left; nlinarith
          · right; nlinarith
        have h2 : E r * E s ≤ 5 / 4 * (5 / 4) := by gcongr
        have h3 : E r * E s * ((1 + A) / 2) * ((1 + B) / 2)
            ≤ 5 / 4 * (5 / 4) * ((1 + 1 / 100) / 2) * ((1 + 1 / 100) / 2) := by gcongr
        have h4 : 1 * (1 / 2) ≤ E (r * s) * ((1 + A * B) / 2) :=
          mul_le_mul hz (by linarith) (by norm_num) (by linarith)
        linarith
    · have hprod : E r * E s ≤ 5 / 4 := by
        by_cases h1 : E r ≤ 1
        · nlinarith
        · have h1' : 1 < E r := not_le.mp h1
          have hr2 : r < 4 / 27 := by
            rcases lt_or_ge r (4 / 27) with hc | hc
            · exact hc
            · have := E_eq_one r hc
              linarith
          have hs2 : E s ≤ 1 := by
            apply E_le_one
            left
            nlinarith
          nlinarith
      have h3 : E r * E s * ((1 + A) / 2) * ((1 + B) / 2)
          ≤ 5 / 4 * ((1 + 1 / 100) / 2) * ((1 + 1 / 100) / 2) := by gcongr
      linarith

theorem G_hyp (t : ℕ) (ht : 0 < t) (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    G (r ^ (t + 1)) > G r * G (r ^ t) := by
  obtain ⟨hr0, hr1⟩ := hr
  have hs0 : 0 < r ^ t := pow_pos hr0 t
  have hsr : r ^ t ≤ r := pow_le_of_le_one hr0.le hr1.le (by omega)
  have hcase : r ^ t = r ∨ r ^ t ≤ r ^ 2 := by
    rcases Nat.lt_or_ge t 2 with h | h
    · left
      have : t = 1 := by omega
      rw [this, pow_one]
    · right
      exact pow_le_pow_of_le_one hr0.le hr1.le h
  have hk := key r (r ^ t) hs0 hsr hr1 hcase
  have e1 : r ^ (t + 1) = r * r ^ t := by ring
  rw [e1]
  generalize r ^ t = s at *
  unfold G
  have hpos : 0 < (r * s) ^ 16 := by positivity
  have h2 := mul_lt_mul_of_pos_left hk hpos
  have e2 : r ^ 16 * ((1 + r ^ 64) / 2) * E r * (s ^ 16 * ((1 + s ^ 64) / 2) * E s)
      = (r * s) ^ 16 * (E r * E s * ((1 + r ^ 64) / 2) * ((1 + s ^ 64) / 2)) := by ring
  have e3 : (r * s) ^ 16 * ((1 + (r * s) ^ 64) / 2) * E (r * s)
      = (r * s) ^ 16 * (E (r * s) * ((1 + (r * s) ^ 64) / 2)) := by ring
  rw [gt_iff_lt, e2, e3]
  exact h2

/-! ### Monotonicity, smoothness, boundary values -/

theorem G_pos {y : ℝ} (hy : 0 < y) : 0 < G y := by
  unfold G
  have := E_lb y
  have h1 : 0 < E y := by linarith
  positivity

theorem G_zero : G 0 = 0 := by
  unfold G; norm_num

theorem G_one : G 1 = 1 := by
  unfold G
  rw [E_eq_one 1 (by norm_num)]
  norm_num

theorem G_strictMono : StrictMonoOn G (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  rcases eq_or_lt_of_le ha.1 with h0 | h0
  · rw [← h0, G_zero]
    exact G_pos (by linarith)
  · have hb0 : 0 < b := lt_trans h0 hab
    have hlip := E_lip b a h0 hab.le
    have hdiff : b * (E a - E b) ≤ 156 / 25 * (b - a) := by
      calc b * (E a - E b) ≤ b * |E b - E a| := by
            apply mul_le_mul_of_nonneg_left _ hb0.le
            rw [abs_sub_comm]; exact le_abs_self _
        _ ≤ 156 / 25 * (b - a) := hlip
    have q1 : a ≤ b := hab.le
    have q2 : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ h0.le q1 2
    have q4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ h0.le q1 4
    have q8 : a ^ 8 ≤ b ^ 8 := pow_le_pow_left₀ h0.le q1 8
    have hprod : (a + a) * (a ^ 2 + a ^ 2) * (a ^ 4 + a ^ 4) * (a ^ 8 + a ^ 8)
        ≤ (b + a) * (b ^ 2 + a ^ 2) * (b ^ 4 + a ^ 4) * (b ^ 8 + a ^ 8) := by gcongr
    have h16 : 16 * a ^ 15 * (b - a) ≤ b ^ 16 - a ^ 16 := by
      have e : b ^ 16 - a ^ 16
          = (b - a) * ((b + a) * (b ^ 2 + a ^ 2) * (b ^ 4 + a ^ 4) * (b ^ 8 + a ^ 8)) := by ring
      have e' : 16 * a ^ 15 * (b - a)
          = (b - a) * ((a + a) * (a ^ 2 + a ^ 2) * (a ^ 4 + a ^ 4) * (a ^ 8 + a ^ 8)) := by ring
      rw [e, e']
      exact mul_le_mul_of_nonneg_left hprod (by linarith)
    have hEb := E_lb b
    have hEa := E_lb a
    have hX : b * (18 / 25) * (16 * a ^ 15 * (b - a)) ≤ b * E b * (b ^ 16 - a ^ 16) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hEb hb0.le) h16
      · have : 0 ≤ a ^ 15 * (b - a) := mul_nonneg (by positivity) (by linarith)
        linarith
      · exact mul_nonneg hb0.le (by linarith)
    have hY : a ^ 16 * (b * (E a - E b)) ≤ a ^ 16 * (156 / 25 * (b - a)) :=
      mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hpos : 0 < (b - a) * a ^ 15 * (288 / 25 * b - 156 / 25 * a) :=
      mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)
    have hstep : a ^ 16 * E a < b ^ 16 * E b := by
      have e : b * (b ^ 16 * E b - a ^ 16 * E a)
          = b * E b * (b ^ 16 - a ^ 16) - a ^ 16 * (b * (E a - E b)) := by ring
      have h : 0 < b * (b ^ 16 * E b - a ^ 16 * E a) := by
        rw [e]; linarith
      have h' := (mul_pos_iff_of_pos_left hb0).mp h
      linarith
    have q64 : a ^ 64 ≤ b ^ 64 := pow_le_pow_left₀ h0.le q1 64
    unfold G
    have hpa : 0 < a ^ 16 * E a := mul_pos (by positivity) (by linarith)
    calc a ^ 16 * ((1 + a ^ 64) / 2) * E a = a ^ 16 * E a * ((1 + a ^ 64) / 2) := by ring
      _ ≤ a ^ 16 * E a * ((1 + b ^ 64) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hpa.le
      _ < b ^ 16 * E b * ((1 + b ^ 64) / 2) :=
          mul_lt_mul_of_pos_right hstep (by positivity)
      _ = b ^ 16 * ((1 + b ^ 64) / 2) * E b := by ring

theorem G_contDiff : ContDiff ℝ 1 G := by
  have h1 : ∀ K : ℝ, ContDiff ℝ 1 (fun y : ℝ => hb (K * y - 3)) := by
    intro K
    have h : ContDiff ℝ 1 (fun y : ℝ => 1 - (K * y - 3) ^ 2) := by fun_prop
    exact psq_contDiff.comp h
  have hE : ContDiff ℝ 1 E := by
    unfold E
    exact (((contDiff_const.add (contDiff_const.mul (h1 27))).add
      (contDiff_const.mul (h1 81))).sub (contDiff_const.mul (h1 729)))
  have hp : ContDiff ℝ 1 (fun y : ℝ => y ^ 16 * ((1 + y ^ 64) / 2)) := by fun_prop
  exact hp.mul hE

theorem G_maps (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : G x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, G_zero]
    · exact (G_pos h).le
  · have := G_strictMono.monotoneOn hx ⟨by norm_num, le_rfl⟩ hx.2
    rw [G_one] at this
    exact this

/-! ### The conclusion fails for `r = 1/3`, `m = 2`, `n = 3` -/

theorem E_a : E (1 / 243) = 18 / 25 := by
  unfold E
  rw [hb_zero_of_le (by norm_num : (27 : ℝ) * (1 / 243) - 3 ≤ -1),
    hb_zero_of_le (by norm_num : (81 : ℝ) * (1 / 243) - 3 ≤ -1)]
  have : (729 : ℝ) * (1 / 243) - 3 = 0 := by norm_num
  rw [this, hb_zero]
  norm_num

theorem E_b : E (1 / 9) = 5 / 4 := by
  unfold E
  rw [hb_zero_of_ge (by norm_num : (1 : ℝ) ≤ 81 * (1 / 9) - 3),
    hb_zero_of_ge (by norm_num : (1 : ℝ) ≤ 729 * (1 / 9) - 3)]
  have : (27 : ℝ) * (1 / 9) - 3 = 0 := by norm_num
  rw [this, hb_zero]
  norm_num

theorem E_c : E (1 / 27) = 5 / 4 := by
  unfold E
  rw [hb_zero_of_le (by norm_num : (27 : ℝ) * (1 / 27) - 3 ≤ -1),
    hb_zero_of_ge (by norm_num : (1 : ℝ) ≤ 729 * (1 / 27) - 3)]
  have : (81 : ℝ) * (1 / 27) - 3 = 0 := by norm_num
  rw [this, hb_zero]
  norm_num

theorem G_violation : G ((1 / 3 : ℝ) ^ (2 + 3)) ≤ G ((1 / 3 : ℝ) ^ 2) * G ((1 / 3 : ℝ) ^ 3) := by
  have e1 : ((1 / 3 : ℝ)) ^ (2 + 3) = 1 / 243 := by norm_num
  have e2 : ((1 / 3 : ℝ)) ^ 2 = 1 / 9 := by norm_num
  have e3 : ((1 / 3 : ℝ)) ^ 3 = 1 / 27 := by norm_num
  rw [e1, e2, e3]
  unfold G
  rw [E_a, E_b, E_c]
  norm_num

end OMA.P168372

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168372.main) := by
  intro h
  have h1 := h OMA.P168372.G OMA.P168372.G_maps OMA.P168372.G_contDiff.contDiffOn
    OMA.P168372.G_strictMono OMA.P168372.G_zero OMA.P168372.G_one OMA.P168372.G_hyp
    (1 / 3) ⟨by norm_num, by norm_num⟩ 2 3 (by norm_num) (by norm_num)
  exact absurd h1 (not_lt.mpr OMA.P168372.G_violation)
