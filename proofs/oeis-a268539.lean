import OMAStatements.S_oeis_a268539

namespace OMA.S_oeis_a268539_Proof

open PowerSeries Finset

section ModPowX

private lemma mod_refl (K : ℕ) (f : PowerSeries ℚ) : X ^ K ∣ f - f := by
  simp

private lemma mod_symm {K : ℕ} {f g : PowerSeries ℚ} (h : X ^ K ∣ f - g) :
    X ^ K ∣ g - f := by
  have h1 : g - f = -(f - g) := by ring
  rw [h1]
  exact dvd_neg.mpr h

private lemma mod_trans {K : ℕ} {f g h : PowerSeries ℚ}
    (h1 : X ^ K ∣ f - g) (h2 : X ^ K ∣ g - h) : X ^ K ∣ f - h := by
  have h3 : f - h = (f - g) + (g - h) := by ring
  rw [h3]
  exact dvd_add h1 h2

private lemma mod_add {K : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : X ^ K ∣ f₁ - g₁) (h2 : X ^ K ∣ f₂ - g₂) :
    X ^ K ∣ (f₁ + f₂) - (g₁ + g₂) := by
  have h3 : (f₁ + f₂) - (g₁ + g₂) = (f₁ - g₁) + (f₂ - g₂) := by ring
  rw [h3]
  exact dvd_add h1 h2

private lemma mod_sub {K : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : X ^ K ∣ f₁ - g₁) (h2 : X ^ K ∣ f₂ - g₂) :
    X ^ K ∣ (f₁ - f₂) - (g₁ - g₂) := by
  have h3 : (f₁ - f₂) - (g₁ - g₂) = (f₁ - g₁) - (f₂ - g₂) := by ring
  rw [h3]
  exact dvd_sub h1 h2

private lemma mod_mul {K : ℕ} {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (h1 : X ^ K ∣ f₁ - g₁) (h2 : X ^ K ∣ f₂ - g₂) :
    X ^ K ∣ f₁ * f₂ - g₁ * g₂ := by
  have h3 : f₁ * f₂ - g₁ * g₂ = (f₁ - g₁) * f₂ + g₁ * (f₂ - g₂) := by ring
  rw [h3]
  exact dvd_add (dvd_mul_of_dvd_left h1 f₂) (dvd_mul_of_dvd_right h2 g₁)

private lemma mod_mul_left {K : ℕ} (c : PowerSeries ℚ) {f g : PowerSeries ℚ}
    (h : X ^ K ∣ f - g) : X ^ K ∣ c * f - c * g :=
  mod_mul (mod_refl K c) h

private lemma mod_mul_right {K : ℕ} {f g : PowerSeries ℚ} (c : PowerSeries ℚ)
    (h : X ^ K ∣ f - g) : X ^ K ∣ f * c - g * c :=
  mod_mul h (mod_refl K c)

private lemma mod_sum {ι : Type*} {K : ℕ} (s : Finset ι) (f g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, X ^ K ∣ f i - g i) :
    X ^ K ∣ (∑ i ∈ s, f i) - (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact mod_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma mod_cancel_unit {K : ℕ} {u f g : PowerSeries ℚ}
    (hu : constantCoeff u ≠ 0) (h : X ^ K ∣ u * f - u * g) : X ^ K ∣ f - g := by
  have h1 : f - g = u⁻¹ * (u * f - u * g) := by
    calc
      f - g = 1 * (f - g) := by rw [one_mul]
      _ = (u⁻¹ * u) * (f - g) := by rw [PowerSeries.inv_mul_cancel u hu]
      _ = u⁻¹ * (u * f - u * g) := by ring
  rw [h1]
  exact dvd_mul_of_dvd_right h u⁻¹

private lemma coeff_eq_of_mod {k : ℕ} {f g : PowerSeries ℚ}
    (h : X ^ (k + 1) ∣ f - g) : coeff k f = coeff k g := by
  rw [PowerSeries.X_pow_dvd_iff] at h
  have hk := h k (Nat.lt_succ_self k)
  rw [map_sub, sub_eq_zero] at hk
  exact hk

private lemma X_dvd_pow {n : ℕ} (hn : 1 ≤ n) : (X : PowerSeries ℚ) ∣ X ^ n :=
  dvd_pow_self X (by omega)

private lemma X_pow_dvd_pow {K n : ℕ} (hn : K ≤ n) : (X : PowerSeries ℚ) ^ K ∣ X ^ n :=
  pow_dvd_pow X hn

private lemma X_pow_dvd_mul_pow {K m : ℕ} {z : PowerSeries ℚ} (hz : X ∣ z) (hm : K ≤ m) :
    X ^ K ∣ z ^ m :=
  dvd_trans (X_pow_dvd_pow hm) (pow_dvd_pow_of_dvd hz m)

private lemma constantCoeff_one_sub {a : PowerSeries ℚ} (ha : X ∣ a) :
    constantCoeff (1 - a) = 1 := by
  rw [PowerSeries.X_dvd_iff] at ha
  simp [map_sub, ha]

private lemma constantCoeff_one_add {a : PowerSeries ℚ} (ha : X ∣ a) :
    constantCoeff (1 + a) = 1 := by
  rw [PowerSeries.X_dvd_iff] at ha
  simp [map_add, ha]

end ModPowX

section QPochhammer

private def qPoch {R : Type*} [CommRing R] (a Q : R) (m : ℕ) : R :=
  ∏ j ∈ Finset.range m, (1 - a * Q ^ j)

private lemma qPoch_zero {R : Type*} [CommRing R] (a Q : R) : qPoch a Q 0 = 1 := by
  simp [qPoch]

private lemma qPoch_succ {R : Type*} [CommRing R] (a Q : R) (m : ℕ) :
    qPoch a Q (m + 1) = qPoch a Q m * (1 - a * Q ^ m) := by
  simp [qPoch, Finset.prod_range_succ]

private lemma qPoch_succ_left {R : Type*} [CommRing R] (a Q : R) (m : ℕ) :
    qPoch a Q (m + 1) = (1 - a) * qPoch (a * Q) Q m := by
  rw [qPoch, Finset.prod_range_succ', pow_zero, mul_one, mul_comm, qPoch]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [pow_succ', mul_assoc]

private lemma qPoch_add {R : Type*} [CommRing R] (a Q : R) (m n : ℕ) :
    qPoch a Q (m + n) = qPoch a Q m * qPoch (a * Q ^ m) Q n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [← add_assoc, qPoch_succ, qPoch_succ, ih, mul_assoc]
    congr 2
    rw [pow_add, mul_assoc]

private lemma constantCoeff_qPoch {a Q : PowerSeries ℚ} (ha : X ∣ a) (m : ℕ) :
    constantCoeff (qPoch a Q m) = 1 := by
  induction m with
  | zero => simp [qPoch_zero]
  | succ m ih =>
    rw [qPoch_succ, map_mul, ih, one_mul]
    exact constantCoeff_one_sub (dvd_mul_of_dvd_left ha (Q ^ m))

private lemma constantCoeff_qPoch_ne_zero {a Q : PowerSeries ℚ} (ha : X ∣ a) (m : ℕ) :
    constantCoeff (qPoch a Q m) ≠ 0 := by
  rw [constantCoeff_qPoch ha m]
  exact one_ne_zero

private lemma qPoch_mod_one {K : ℕ} {a : PowerSeries ℚ} (Q : PowerSeries ℚ)
    (ha : X ^ K ∣ a) (m : ℕ) : X ^ K ∣ qPoch a Q m - 1 := by
  induction m with
  | zero => simp [qPoch_zero]
  | succ m ih =>
    rw [qPoch_succ]
    have h1 : qPoch a Q m * (1 - a * Q ^ m) - 1 = (qPoch a Q m - 1) - qPoch a Q m * (a * Q ^ m) := by
      ring
    rw [h1]
    exact dvd_sub ih (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left ha (Q ^ m)) _)

private lemma qPoch_X_mul_neg_X (m : ℕ) :
    qPoch (X : PowerSeries ℚ) X m * qPoch (-X) X m = qPoch (X ^ 2) (X ^ 2) m := by
  simp only [qPoch, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

private lemma qPoch_X_even_odd (n : ℕ) :
    qPoch (X : PowerSeries ℚ) X (2 * n) = qPoch (X ^ 2) (X ^ 2) n * qPoch X (X ^ 2) n := by
  induction n with
  | zero => simp [qPoch_zero]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, qPoch_succ, qPoch_succ, ih,
      qPoch_succ, qPoch_succ]
    ring

private lemma qPoch_neg_X_eq_prod_Icc (m : ℕ) :
    qPoch (-X : PowerSeries ℚ) X m = ∏ k ∈ Finset.Icc 1 m, (1 + X ^ k) := by
  simp only [qPoch]
  refine Finset.prod_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_Icc]
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro j _
    omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    omega
  · intro j _
    rw [pow_succ']
    ring

end QPochhammer

section ModularGauss

private noncomputable def qBinomSum (K : ℕ) (a Q z : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ m ∈ Finset.range K, qPoch a Q m * (qPoch Q Q m)⁻¹ * z ^ m

private lemma qBinomSum_rel1 (K : ℕ) (a Q z : PowerSeries ℚ) :
    (1 - a) * qBinomSum K (a * Q) Q z = qBinomSum K a Q z - a * qBinomSum K a Q (Q * z) := by
  simp only [qBinomSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hq : (1 - a) * qPoch (a * Q) Q m = qPoch a Q m * (1 - a * Q ^ m) := by
    rw [← qPoch_succ_left, qPoch_succ]
  calc
    (1 - a) * (qPoch (a * Q) Q m * (qPoch Q Q m)⁻¹ * z ^ m)
        = ((1 - a) * qPoch (a * Q) Q m) * (qPoch Q Q m)⁻¹ * z ^ m := by ring
    _ = (qPoch a Q m * (1 - a * Q ^ m)) * (qPoch Q Q m)⁻¹ * z ^ m := by rw [hq]
    _ = qPoch a Q m * (qPoch Q Q m)⁻¹ * z ^ m -
          a * (qPoch a Q m * (qPoch Q Q m)⁻¹ * (Q * z) ^ m) := by
        rw [mul_pow]; ring

private lemma qBinomSum_rel2 (K : ℕ) (a Q z : PowerSeries ℚ) (hQ : X ∣ Q) (hz : X ∣ z) :
    X ^ K ∣ (qBinomSum K a Q z - qBinomSum K a Q (Q * z)) -
      z * (1 - a) * qBinomSum K (a * Q) Q z := by
  cases K with
  | zero => simp
  | succ K =>
    have hdiff : qBinomSum (K + 1) a Q z - qBinomSum (K + 1) a Q (Q * z) =
        ∑ m ∈ Finset.range K, qPoch a Q (m + 1) * (qPoch Q Q (m + 1))⁻¹ * z ^ (m + 1) *
          (1 - Q ^ (m + 1)) := by
      simp only [qBinomSum, ← Finset.sum_sub_distrib]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, qPoch_zero, mul_one, sub_self, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow]
      ring
    have hterm : ∀ m : ℕ,
        qPoch a Q (m + 1) * (qPoch Q Q (m + 1))⁻¹ * z ^ (m + 1) * (1 - Q ^ (m + 1)) =
          z * (1 - a) * (qPoch (a * Q) Q m * (qPoch Q Q m)⁻¹ * z ^ m) := by
      intro m
      have hQ1 : constantCoeff (1 - Q ^ (m + 1)) ≠ 0 := by
        rw [constantCoeff_one_sub (dvd_pow hQ (Nat.succ_ne_zero m))]
        exact one_ne_zero
      have hQm : constantCoeff (qPoch Q Q m) ≠ 0 := constantCoeff_qPoch_ne_zero hQ m
      have hinv : (qPoch Q Q (m + 1))⁻¹ * (1 - Q ^ (m + 1)) = (qPoch Q Q m)⁻¹ := by
        calc
          (qPoch Q Q (m + 1))⁻¹ * (1 - Q ^ (m + 1))
              = (1 - Q ^ (m + 1))⁻¹ * (1 - Q ^ (m + 1)) * (qPoch Q Q m)⁻¹ := by
                rw [qPoch_succ, ← pow_succ', PowerSeries.mul_inv_rev]; ring
          _ = (qPoch Q Q m)⁻¹ := by
                rw [PowerSeries.inv_mul_cancel _ hQ1, one_mul]
      calc
        qPoch a Q (m + 1) * (qPoch Q Q (m + 1))⁻¹ * z ^ (m + 1) * (1 - Q ^ (m + 1))
            = qPoch a Q (m + 1) * ((qPoch Q Q (m + 1))⁻¹ * (1 - Q ^ (m + 1))) * z ^ (m + 1) := by
                ring
        _ = qPoch a Q (m + 1) * (qPoch Q Q m)⁻¹ * z ^ (m + 1) := by rw [hinv]
        _ = ((1 - a) * qPoch (a * Q) Q m) * (qPoch Q Q m)⁻¹ * (z * z ^ m) := by
              rw [qPoch_succ_left, pow_succ']
        _ = z * (1 - a) * (qPoch (a * Q) Q m * (qPoch Q Q m)⁻¹ * z ^ m) := by ring
    rw [hdiff]
    simp_rw [hterm, ← Finset.mul_sum]
    have hlast : qBinomSum K (a * Q) Q z - qBinomSum (K + 1) (a * Q) Q z =
        -(qPoch (a * Q) Q K * (qPoch Q Q K)⁻¹ * z ^ K) := by
      simp only [qBinomSum, Finset.sum_range_succ]
      ring
    have hrewrite :
        z * (1 - a) * (∑ m ∈ Finset.range K, qPoch (a * Q) Q m * (qPoch Q Q m)⁻¹ * z ^ m) -
          z * (1 - a) * qBinomSum (K + 1) (a * Q) Q z =
        -((1 - a) * qPoch (a * Q) Q K * (qPoch Q Q K)⁻¹ * z ^ (K + 1)) := by
      have h1 : (∑ m ∈ Finset.range K, qPoch (a * Q) Q m * (qPoch Q Q m)⁻¹ * z ^ m) =
          qBinomSum K (a * Q) Q z := rfl
      rw [h1, ← mul_sub, hlast, pow_succ]
      ring
    rw [hrewrite]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hz (K + 1)) _)

private lemma qBinomSum_step (K : ℕ) (a Q z : PowerSeries ℚ) (hQ : X ∣ Q) (hz : X ∣ z) :
    X ^ K ∣ qBinomSum K a Q z -
      (1 - a * z) * (1 - z)⁻¹ * qBinomSum K a Q (Q * z) := by
  have hz1 : constantCoeff (1 - z) ≠ 0 := by
    rw [constantCoeff_one_sub hz]
    exact one_ne_zero
  have h0 := qBinomSum_rel2 K a Q z hQ hz
  rw [mul_assoc z, qBinomSum_rel1] at h0
  have h1 : (qBinomSum K a Q z - qBinomSum K a Q (Q * z)) -
      z * (qBinomSum K a Q z - a * qBinomSum K a Q (Q * z)) =
      (1 - z) * qBinomSum K a Q z - (1 - a * z) * qBinomSum K a Q (Q * z) := by
    ring
  rw [h1] at h0
  have h2 : qBinomSum K a Q z - (1 - a * z) * (1 - z)⁻¹ * qBinomSum K a Q (Q * z) =
      (1 - z)⁻¹ * ((1 - z) * qBinomSum K a Q z - (1 - a * z) * qBinomSum K a Q (Q * z)) := by
    calc
      qBinomSum K a Q z - (1 - a * z) * (1 - z)⁻¹ * qBinomSum K a Q (Q * z)
          = ((1 - z)⁻¹ * (1 - z)) * qBinomSum K a Q z -
              (1 - z)⁻¹ * ((1 - a * z) * qBinomSum K a Q (Q * z)) := by
            rw [PowerSeries.inv_mul_cancel _ hz1, one_mul]
            ring
      _ = (1 - z)⁻¹ * ((1 - z) * qBinomSum K a Q z - (1 - a * z) * qBinomSum K a Q (Q * z)) := by
            ring
  rw [h2]
  exact dvd_mul_of_dvd_right h0 _

private lemma qBinomSum_iter (K : ℕ) (a Q z : PowerSeries ℚ) (hQ : X ∣ Q) (hz : X ∣ z) :
    ∀ j : ℕ, X ^ K ∣ qBinomSum K a Q z -
      qPoch (a * z) Q j * (qPoch z Q j)⁻¹ * qBinomSum K a Q (Q ^ j * z) := by
  intro j
  induction j with
  | zero => simp [qPoch_zero]
  | succ j ih =>
    have hQz : X ∣ Q ^ j * z := dvd_mul_of_dvd_right hz (Q ^ j)
    have hstep := qBinomSum_step K a Q (Q ^ j * z) hQ hQz
    have hmul := mod_mul_left (qPoch (a * z) Q j * (qPoch z Q j)⁻¹) hstep
    have h_eq : qPoch (a * z) Q j * (qPoch z Q j)⁻¹ *
        ((1 - a * (Q ^ j * z)) * (1 - Q ^ j * z)⁻¹ * qBinomSum K a Q (Q * (Q ^ j * z))) =
        qPoch (a * z) Q (j + 1) * (qPoch z Q (j + 1))⁻¹ * qBinomSum K a Q (Q ^ (j + 1) * z) := by
      rw [qPoch_succ, qPoch_succ, PowerSeries.mul_inv_rev, pow_succ']
      have h1 : 1 - a * (Q ^ j * z) = 1 - a * z * Q ^ j := by ring
      have h2 : 1 - Q ^ j * z = 1 - z * Q ^ j := by ring
      rw [h1, h2]
      ring
    rw [h_eq] at hmul
    exact mod_trans ih hmul

private lemma qBinomSum_mod (K : ℕ) (a Q z : PowerSeries ℚ) (hQ : X ∣ Q) (hz : X ∣ z) :
    X ^ K ∣ qBinomSum K a Q z - qPoch (a * z) Q K * (qPoch z Q K)⁻¹ := by
  cases K with
  | zero => simp
  | succ K =>
    have hit := qBinomSum_iter (K + 1) a Q z hQ hz (K + 1)
    have htail : X ^ (K + 1) ∣ qBinomSum (K + 1) a Q (Q ^ (K + 1) * z) - 1 := by
      simp only [qBinomSum]
      rw [Finset.sum_range_succ']
      simp only [pow_zero, qPoch_zero, mul_one, inv_one]
      have h1 : (∑ x ∈ Finset.range K, qPoch a Q (x + 1) * (qPoch Q Q (x + 1))⁻¹ *
          (Q ^ (K + 1) * z) ^ (x + 1)) + 1 - 1 =
          ∑ x ∈ Finset.range K, qPoch a Q (x + 1) * (qPoch Q Q (x + 1))⁻¹ *
            (Q ^ (K + 1) * z) ^ (x + 1) := by ring
      rw [h1]
      refine Finset.dvd_sum fun m _ => ?_
      have hpow : X ^ (K + 1) ∣ (Q ^ (K + 1) * z) ^ (m + 1) := by
        rw [mul_pow]
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow_of_dvd hQ (K + 1))
          (dvd_pow_self _ (Nat.succ_ne_zero m))) _
      exact dvd_mul_of_dvd_right hpow _
    have hmul := mod_mul_left (qPoch (a * z) Q (K + 1) * (qPoch z Q (K + 1))⁻¹) htail
    rw [mul_one] at hmul
    exact mod_trans hit hmul

private lemma qPoch_ratio_mod (K : ℕ) {B C Q : PowerSeries ℚ}
    (hB : X ∣ B) (hC : X ∣ C) (hQ : X ^ K ∣ Q ^ K) (m : ℕ) :
    X ^ K ∣ qPoch B Q m * (qPoch C Q m)⁻¹ -
      (qPoch B Q K * (qPoch C Q K)⁻¹) * (qPoch (C * Q ^ m) Q K * (qPoch (B * Q ^ m) Q K)⁻¹) := by
  have hC_ne : constantCoeff (qPoch C Q m) ≠ 0 := constantCoeff_qPoch_ne_zero hC m
  have hCK_ne : constantCoeff (qPoch C Q K) ≠ 0 := constantCoeff_qPoch_ne_zero hC K
  have hBQ_ne : constantCoeff (qPoch (B * Q ^ m) Q K) ≠ 0 :=
    constantCoeff_qPoch_ne_zero (dvd_mul_of_dvd_left hB _) K
  have hBQK_1 : X ^ K ∣ qPoch (B * Q ^ K) Q m - 1 :=
    qPoch_mod_one Q (dvd_mul_of_dvd_right hQ B) m
  have hCQK_1 : X ^ K ∣ qPoch (C * Q ^ K) Q m - 1 :=
    qPoch_mod_one Q (dvd_mul_of_dvd_right hQ C) m
  have h1 : X ^ K ∣ qPoch B Q (m + K) - qPoch B Q K := by
    rw [add_comm m K, qPoch_add]
    have hm := mod_mul_left (qPoch B Q K) hBQK_1
    rwa [mul_one] at hm
  have h2 : X ^ K ∣ qPoch C Q (m + K) - qPoch C Q K := by
    rw [add_comm m K, qPoch_add]
    have hm := mod_mul_left (qPoch C Q K) hCQK_1
    rwa [mul_one] at hm
  have h1' : X ^ K ∣ qPoch B Q m * qPoch (B * Q ^ m) Q K - qPoch B Q K := by
    rwa [← qPoch_add]
  have h2' : X ^ K ∣ qPoch C Q m * qPoch (C * Q ^ m) Q K - qPoch C Q K := by
    rwa [← qPoch_add]
  have hclear : X ^ K ∣
      (qPoch C Q m * qPoch C Q K * qPoch (B * Q ^ m) Q K) * (qPoch B Q m * (qPoch C Q m)⁻¹) -
      (qPoch C Q m * qPoch C Q K * qPoch (B * Q ^ m) Q K) *
        ((qPoch B Q K * (qPoch C Q K)⁻¹) * (qPoch (C * Q ^ m) Q K * (qPoch (B * Q ^ m) Q K)⁻¹)) := by
    have hL : (qPoch C Q m * qPoch C Q K * qPoch (B * Q ^ m) Q K) *
        (qPoch B Q m * (qPoch C Q m)⁻¹) =
        qPoch C Q K * (qPoch B Q m * qPoch (B * Q ^ m) Q K) := by
      calc
        _ = (qPoch C Q m * (qPoch C Q m)⁻¹) * qPoch C Q K *
              (qPoch B Q m * qPoch (B * Q ^ m) Q K) := by ring
        _ = qPoch C Q K * (qPoch B Q m * qPoch (B * Q ^ m) Q K) := by
              rw [PowerSeries.mul_inv_cancel _ hC_ne, one_mul]
    have hR : (qPoch C Q m * qPoch C Q K * qPoch (B * Q ^ m) Q K) *
        ((qPoch B Q K * (qPoch C Q K)⁻¹) * (qPoch (C * Q ^ m) Q K * (qPoch (B * Q ^ m) Q K)⁻¹)) =
        qPoch B Q K * (qPoch C Q m * qPoch (C * Q ^ m) Q K) := by
      calc
        _ = (qPoch C Q K * (qPoch C Q K)⁻¹) * (qPoch (B * Q ^ m) Q K * (qPoch (B * Q ^ m) Q K)⁻¹) *
              (qPoch B Q K * (qPoch C Q m * qPoch (C * Q ^ m) Q K)) := by ring
        _ = qPoch B Q K * (qPoch C Q m * qPoch (C * Q ^ m) Q K) := by
              rw [PowerSeries.mul_inv_cancel _ hCK_ne, PowerSeries.mul_inv_cancel _ hBQ_ne,
                one_mul, one_mul]
    rw [hL, hR]
    have ha := mod_mul_left (qPoch C Q K) h1'
    have hb := mod_mul_left (qPoch B Q K) (mod_symm h2')
    rw [mul_comm (qPoch C Q K) (qPoch B Q K)] at ha
    exact mod_trans ha hb
  refine mod_cancel_unit ?_ hclear
  simp [map_mul, hC_ne, hCK_ne, hBQ_ne]

private lemma qPoch_shift_ratio_mod (K : ℕ) {U V Q : PowerSeries ℚ}
    (hU : X ∣ U) (hV : X ∣ V) (hQ : X ^ K ∣ Q ^ K) (i : ℕ) :
    X ^ K ∣ qPoch (U * Q ^ i) Q K * (qPoch (V * Q ^ i) Q K)⁻¹ -
      (qPoch U Q K * (qPoch V Q K)⁻¹) * (qPoch V Q i * (qPoch U Q i)⁻¹) := by
  have hVi_ne : constantCoeff (qPoch V Q i) ≠ 0 := constantCoeff_qPoch_ne_zero hV i
  have hUi_ne : constantCoeff (qPoch U Q i) ≠ 0 := constantCoeff_qPoch_ne_zero hU i
  have hVK_ne : constantCoeff (qPoch V Q K) ≠ 0 := constantCoeff_qPoch_ne_zero hV K
  have hViK_ne : constantCoeff (qPoch (V * Q ^ i) Q K) ≠ 0 :=
    constantCoeff_qPoch_ne_zero (dvd_mul_of_dvd_left hV _) K
  have h1 : X ^ K ∣ qPoch U Q i * qPoch (U * Q ^ i) Q K - qPoch U Q K := by
    rw [← qPoch_add, add_comm i K, qPoch_add]
    have hm := mod_mul_left (qPoch U Q K) (qPoch_mod_one Q (dvd_mul_of_dvd_right hQ U) i)
    rwa [mul_one] at hm
  have h2 : X ^ K ∣ qPoch V Q i * qPoch (V * Q ^ i) Q K - qPoch V Q K := by
    rw [← qPoch_add, add_comm i K, qPoch_add]
    have hm := mod_mul_left (qPoch V Q K) (qPoch_mod_one Q (dvd_mul_of_dvd_right hQ V) i)
    rwa [mul_one] at hm
  have hclear : X ^ K ∣
      (qPoch (V * Q ^ i) Q K * qPoch V Q K * qPoch U Q i) *
        (qPoch (U * Q ^ i) Q K * (qPoch (V * Q ^ i) Q K)⁻¹) -
      (qPoch (V * Q ^ i) Q K * qPoch V Q K * qPoch U Q i) *
        ((qPoch U Q K * (qPoch V Q K)⁻¹) * (qPoch V Q i * (qPoch U Q i)⁻¹)) := by
    have hL : (qPoch (V * Q ^ i) Q K * qPoch V Q K * qPoch U Q i) *
        (qPoch (U * Q ^ i) Q K * (qPoch (V * Q ^ i) Q K)⁻¹) =
        qPoch V Q K * (qPoch U Q i * qPoch (U * Q ^ i) Q K) := by
      calc
        _ = (qPoch (V * Q ^ i) Q K * (qPoch (V * Q ^ i) Q K)⁻¹) *
              qPoch V Q K * (qPoch U Q i * qPoch (U * Q ^ i) Q K) := by ring
        _ = qPoch V Q K * (qPoch U Q i * qPoch (U * Q ^ i) Q K) := by
              rw [PowerSeries.mul_inv_cancel _ hViK_ne, one_mul]
    have hR : (qPoch (V * Q ^ i) Q K * qPoch V Q K * qPoch U Q i) *
        ((qPoch U Q K * (qPoch V Q K)⁻¹) * (qPoch V Q i * (qPoch U Q i)⁻¹)) =
        qPoch U Q K * (qPoch V Q i * qPoch (V * Q ^ i) Q K) := by
      calc
        _ = (qPoch V Q K * (qPoch V Q K)⁻¹) * (qPoch U Q i * (qPoch U Q i)⁻¹) *
              (qPoch U Q K * (qPoch V Q i * qPoch (V * Q ^ i) Q K)) := by ring
        _ = qPoch U Q K * (qPoch V Q i * qPoch (V * Q ^ i) Q K) := by
              rw [PowerSeries.mul_inv_cancel _ hVK_ne, PowerSeries.mul_inv_cancel _ hUi_ne,
                one_mul, one_mul]
    rw [hL, hR]
    have ha := mod_mul_left (qPoch V Q K) h1
    have hb := mod_mul_left (qPoch U Q K) (mod_symm h2)
    rw [mul_comm (qPoch V Q K) (qPoch U Q K)] at ha
    exact mod_trans ha hb
  refine mod_cancel_unit ?_ hclear
  simp [map_mul, hViK_ne, hVK_ne, hUi_ne]

private lemma gauss_2phi1_mod (K : ℕ) {A B Q Z : PowerSeries ℚ}
    (_hA : X ∣ A) (hB : X ∣ B) (hQ : X ∣ Q) (hZ : X ∣ Z) :
    X ^ K ∣
      (∑ m ∈ Finset.range K,
        qPoch A Q m * qPoch B Q m * (qPoch Q Q m * qPoch (A * B * Z) Q m)⁻¹ * Z ^ m) -
      qPoch (B * Z) Q K * qPoch (A * Z) Q K * (qPoch (A * B * Z) Q K * qPoch Z Q K)⁻¹ := by
  have hQK : X ^ K ∣ Q ^ K := pow_dvd_pow_of_dvd hQ K
  have hABZ : X ∣ A * B * Z := dvd_mul_of_dvd_right hZ (A * B)
  have hAZ : X ∣ A * Z := dvd_mul_of_dvd_right hZ A
  have hstep1 : X ^ K ∣
      (∑ m ∈ Finset.range K,
        qPoch A Q m * qPoch B Q m * (qPoch Q Q m * qPoch (A * B * Z) Q m)⁻¹ * Z ^ m) -
      (qPoch B Q K * (qPoch (A * B * Z) Q K)⁻¹) *
        (∑ m ∈ Finset.range K,
          (qPoch A Q m * (qPoch Q Q m)⁻¹ * Z ^ m) *
            qBinomSum K (A * Z) Q (B * Q ^ m)) := by
    rw [Finset.mul_sum]
    refine mod_sum (Finset.range K) _ _ fun m _ => ?_
    have hrat := qPoch_ratio_mod K hB hABZ hQK m
    have hbin := qBinomSum_mod K (A * Z) Q (B * Q ^ m) hQ (dvd_mul_of_dvd_left hB _)
    have hmul1 : X ^ K ∣ qPoch B Q m * (qPoch (A * B * Z) Q m)⁻¹ -
        (qPoch B Q K * (qPoch (A * B * Z) Q K)⁻¹) * qBinomSum K (A * Z) Q (B * Q ^ m) := by
      refine mod_trans hrat (mod_mul_left _ (mod_symm ?_))
      rwa [show A * Z * (B * Q ^ m) = A * B * Z * Q ^ m by ring] at hbin
    have hmul2 := mod_mul_left (qPoch A Q m * (qPoch Q Q m)⁻¹ * Z ^ m) hmul1
    have hL : qPoch A Q m * (qPoch Q Q m)⁻¹ * Z ^ m * (qPoch B Q m * (qPoch (A * B * Z) Q m)⁻¹) =
        qPoch A Q m * qPoch B Q m * (qPoch Q Q m * qPoch (A * B * Z) Q m)⁻¹ * Z ^ m := by
      rw [PowerSeries.mul_inv_rev]
      ring
    have hR : qPoch A Q m * (qPoch Q Q m)⁻¹ * Z ^ m *
        (qPoch B Q K * (qPoch (A * B * Z) Q K)⁻¹ * qBinomSum K (A * Z) Q (B * Q ^ m)) =
        qPoch B Q K * (qPoch (A * B * Z) Q K)⁻¹ *
          (qPoch A Q m * (qPoch Q Q m)⁻¹ * Z ^ m * qBinomSum K (A * Z) Q (B * Q ^ m)) := by
      ring
    rwa [hL, hR] at hmul2
  have hswap :
      (∑ m ∈ Finset.range K,
        (qPoch A Q m * (qPoch Q Q m)⁻¹ * Z ^ m) * qBinomSum K (A * Z) Q (B * Q ^ m)) =
      ∑ i ∈ Finset.range K,
        (qPoch (A * Z) Q i * (qPoch Q Q i)⁻¹ * B ^ i) * qBinomSum K A Q (Z * Q ^ i) := by
    simp only [qBinomSum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, mul_pow]
    ring
  have hstep2 : X ^ K ∣
      (∑ i ∈ Finset.range K,
        (qPoch (A * Z) Q i * (qPoch Q Q i)⁻¹ * B ^ i) * qBinomSum K A Q (Z * Q ^ i)) -
      (qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) * qBinomSum K Z Q B := by
    have hrhs : (qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) * qBinomSum K Z Q B =
        ∑ i ∈ Finset.range K, (qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) *
          (qPoch Z Q i * (qPoch Q Q i)⁻¹ * B ^ i) := by
      rw [qBinomSum, Finset.mul_sum]
    rw [hrhs]
    refine mod_sum (Finset.range K) _ _ fun i _ => ?_
    have hbin2 := qBinomSum_mod K A Q (Z * Q ^ i) hQ (dvd_mul_of_dvd_left hZ _)
    have hsh := qPoch_shift_ratio_mod K hAZ hZ hQK i
    have hcomb := mod_trans hbin2 (by rwa [mul_assoc A Z (Q ^ i)] at hsh)
    have hmul := mod_mul_left (qPoch (A * Z) Q i * (qPoch Q Q i)⁻¹ * B ^ i) hcomb
    have hAZi_ne : constantCoeff (qPoch (A * Z) Q i) ≠ 0 := constantCoeff_qPoch_ne_zero hAZ i
    have hR : (qPoch (A * Z) Q i * (qPoch Q Q i)⁻¹ * B ^ i) *
        ((qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) * (qPoch Z Q i * (qPoch (A * Z) Q i)⁻¹)) =
        (qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) * (qPoch Z Q i * (qPoch Q Q i)⁻¹ * B ^ i) := by
      calc
        _ = (qPoch (A * Z) Q i * (qPoch (A * Z) Q i)⁻¹) *
              ((qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) *
                (qPoch Z Q i * (qPoch Q Q i)⁻¹ * B ^ i)) := by ring
        _ = _ := by rw [PowerSeries.mul_inv_cancel _ hAZi_ne, one_mul]
    rwa [hR] at hmul
  have hstep3 : X ^ K ∣
      (qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) * qBinomSum K Z Q B -
      (qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) * (qPoch (B * Z) Q K * (qPoch B Q K)⁻¹) := by
    have hbin3 := qBinomSum_mod K Z Q B hQ hB
    rw [show Z * B = B * Z by ring] at hbin3
    exact mod_mul_left _ hbin3
  have hcombine := mod_trans hstep1 (mod_mul_left (qPoch B Q K * (qPoch (A * B * Z) Q K)⁻¹)
    (by rw [hswap]; exact mod_trans hstep2 hstep3))
  have hBK_ne : constantCoeff (qPoch B Q K) ≠ 0 := constantCoeff_qPoch_ne_zero hB K
  have hfinal :
      (qPoch B Q K * (qPoch (A * B * Z) Q K)⁻¹) *
        ((qPoch (A * Z) Q K * (qPoch Z Q K)⁻¹) * (qPoch (B * Z) Q K * (qPoch B Q K)⁻¹)) =
      qPoch (B * Z) Q K * qPoch (A * Z) Q K * (qPoch (A * B * Z) Q K * qPoch Z Q K)⁻¹ := by
    calc
      _ = (qPoch B Q K * (qPoch B Q K)⁻¹) *
            (qPoch (B * Z) Q K * qPoch (A * Z) Q K *
              ((qPoch (A * B * Z) Q K)⁻¹ * (qPoch Z Q K)⁻¹)) := by ring
      _ = qPoch (B * Z) Q K * qPoch (A * Z) Q K * (qPoch (A * B * Z) Q K * qPoch Z Q K)⁻¹ := by
            rw [PowerSeries.mul_inv_cancel _ hBK_ne, one_mul, PowerSeries.mul_inv_rev,
              mul_comm (qPoch Z Q K)⁻¹ (qPoch (A * B * Z) Q K)⁻¹]
  rwa [hfinal] at hcombine

private lemma qPoch_X2_add (r m : ℕ) :
    qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) (r + m) =
      qPoch (X ^ 2) (X ^ 2) r * qPoch (X ^ (2 * r + 2)) (X ^ 2) m := by
  rw [qPoch_add, ← pow_mul, ← pow_add, show 2 + 2 * r = 2 * r + 2 by omega]

private lemma qPoch_X_add (r m : ℕ) :
    qPoch (X : PowerSeries ℚ) (X ^ 2) (r + m) =
      qPoch X (X ^ 2) r * qPoch (X ^ (2 * r + 1)) (X ^ 2) m := by
  rw [qPoch_add, ← pow_mul, ← pow_succ']

private lemma qPoch_X4_add (r m : ℕ) :
    qPoch (X ^ 4 : PowerSeries ℚ) (X ^ 2) (2 * r + m) =
      qPoch (X ^ 4) (X ^ 2) (2 * r) * qPoch (X ^ (4 * r + 4)) (X ^ 2) m := by
  rw [qPoch_add, ← pow_mul, ← pow_add, show 4 + 2 * (2 * r) = 4 * r + 4 by ring]

private lemma bailey_hIco (r K : ℕ) :
    (∑ n ∈ Finset.Ico r K,
      qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) n * qPoch X (X ^ 2) n * X ^ n *
        (qPoch (X ^ 2) (X ^ 2) (n - r) * qPoch (X ^ 4) (X ^ 2) (n + r))⁻¹) =
    qPoch (X ^ 2) (X ^ 2) r * qPoch X (X ^ 2) r * (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹ * X ^ r *
      ∑ m ∈ Finset.range (K - r),
        qPoch (X ^ (2 * r + 2)) (X ^ 2) m * qPoch (X ^ (2 * r + 1)) (X ^ 2) m *
          (qPoch (X ^ 2) (X ^ 2) m * qPoch (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_nbij' (fun n => n - r) (fun m => r + m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Ico] at hn
    rw [Finset.mem_range]
    omega
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_Ico]
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    omega
  · intro m _
    omega
  · intro n hn
    rw [Finset.mem_Ico] at hn
    set m := n - r
    have hn_eq : n = r + m := by omega
    have hnr : n + r = 2 * r + m := by omega
    rw [hnr, hn_eq, qPoch_X2_add r m, qPoch_X_add r m, qPoch_X4_add r m, pow_add]
    simp only [PowerSeries.mul_inv_rev]
    ring

private lemma bailey_htrunc (K r : ℕ) (hr : r ≤ K) :
    (X : PowerSeries ℚ) ^ K ∣
      X ^ r * (∑ m ∈ Finset.range (K - r),
        qPoch (X ^ (2 * r + 2)) (X ^ 2) m * qPoch (X ^ (2 * r + 1)) (X ^ 2) m *
          (qPoch (X ^ 2) (X ^ 2) m * qPoch (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m) -
      X ^ r * (∑ m ∈ Finset.range K,
        qPoch (X ^ (2 * r + 2)) (X ^ 2) m * qPoch (X ^ (2 * r + 1)) (X ^ 2) m *
          (qPoch (X ^ 2) (X ^ 2) m * qPoch (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m) := by
  have hsplit : Finset.range K = Finset.range (K - r) ∪ Finset.Ico (K - r) K := by
    ext m
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range (K - r)) (Finset.Ico (K - r) K) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_range] at hm1
    rw [Finset.mem_Ico] at hm2
    omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  simp only [Finset.mul_sum]
  have hsub : ∀ a b : PowerSeries ℚ, a - (a + b) = -b := fun a b => by ring
  rw [hsub, dvd_neg]
  refine Finset.dvd_sum fun m hm => ?_
  rw [Finset.mem_Ico] at hm
  have hpow : (X : PowerSeries ℚ) ^ K ∣ X ^ r * X ^ m := by
    rw [← pow_add]
    exact X_pow_dvd_pow (by omega)
  have hrew : (X : PowerSeries ℚ) ^ r * (qPoch (X ^ (2 * r + 2)) (X ^ 2) m *
      qPoch (X ^ (2 * r + 1)) (X ^ 2) m *
      (qPoch (X ^ 2) (X ^ 2) m * qPoch (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m) =
      (qPoch (X ^ (2 * r + 2)) (X ^ 2) m * qPoch (X ^ (2 * r + 1)) (X ^ 2) m *
        (qPoch (X ^ 2) (X ^ 2) m * qPoch (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹) * (X ^ r * X ^ m) := by
    ring
  rw [hrew]
  exact dvd_mul_of_dvd_right hpow _

private lemma bailey_hrat2 (K r : ℕ) :
    (X : PowerSeries ℚ) ^ K ∣
      qPoch (X ^ 2) (X ^ 2) r * qPoch X (X ^ 2) r * (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
        (X ^ r * (qPoch (X ^ (2 * r + 2)) (X ^ 2) K * qPoch (X ^ (2 * r + 3)) (X ^ 2) K *
          (qPoch (X ^ (4 * r + 4)) (X ^ 2) K * qPoch X (X ^ 2) K)⁻¹)) -
      (1 - X ^ 2) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r := by
  have hA1 : qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) r * qPoch (X ^ (2 * r + 2)) (X ^ 2) K =
      qPoch (X ^ 2) (X ^ 2) (r + K) :=
    (qPoch_X2_add r K).symm
  have hA2 : qPoch (X : PowerSeries ℚ) (X ^ 2) r * qPoch (X ^ (2 * r + 3)) (X ^ 2) K *
      (1 - X ^ (2 * r + 1)) = qPoch X (X ^ 2) (r + 1 + K) := by
    have hsplit1 : qPoch (X : PowerSeries ℚ) (X ^ 2) (r + 1) =
        qPoch X (X ^ 2) r * (1 - X ^ (2 * r + 1)) := by
      rw [qPoch_succ, ← pow_mul, ← pow_succ']
    calc
      qPoch (X : PowerSeries ℚ) (X ^ 2) r * qPoch (X ^ (2 * r + 3)) (X ^ 2) K *
          (1 - X ^ (2 * r + 1))
          = qPoch X (X ^ 2) (r + 1) * qPoch (X ^ (2 * r + 3)) (X ^ 2) K := by
            rw [hsplit1]; ring
      _ = qPoch X (X ^ 2) (r + 1 + K) := by
            rw [show 2 * r + 3 = 2 * (r + 1) + 1 by omega, ← qPoch_X_add (r + 1) K]
  have hA3 : qPoch (X ^ 4 : PowerSeries ℚ) (X ^ 2) (2 * r) * qPoch (X ^ (4 * r + 4)) (X ^ 2) K *
      (1 - X ^ 2) = qPoch (X ^ 2) (X ^ 2) (2 * r + K + 1) := by
    rw [← qPoch_X4_add r K, show 2 * r + K + 1 = (2 * r + K) + 1 by omega, qPoch_succ_left]
    rw [show (X ^ 2 : PowerSeries ℚ) * X ^ 2 = X ^ 4 by ring]
    ring
  have hmodA1 : (X : PowerSeries ℚ) ^ K ∣
      qPoch (X ^ 2) (X ^ 2) (r + K) - qPoch (X ^ 2) (X ^ 2) K := by
    rw [add_comm r K, qPoch_add, ← pow_mul, ← pow_add, show 2 + 2 * K = 2 * K + 2 by omega]
    have hm := mod_mul_left (qPoch (X ^ 2) (X ^ 2) K)
      (qPoch_mod_one (X ^ 2) (X_pow_dvd_pow (by omega : K ≤ 2 * K + 2)) r)
    rwa [mul_one] at hm
  have hmodA2 : (X : PowerSeries ℚ) ^ K ∣
      qPoch X (X ^ 2) (r + 1 + K) - qPoch X (X ^ 2) K := by
    rw [add_comm (r + 1) K, qPoch_add, ← pow_mul, ← pow_succ']
    have hm := mod_mul_left (qPoch X (X ^ 2) K)
      (qPoch_mod_one (X ^ 2) (X_pow_dvd_pow (by omega : K ≤ 2 * K + 1)) (r + 1))
    rwa [mul_one] at hm
  have hmodA3 : (X : PowerSeries ℚ) ^ K ∣
      qPoch (X ^ 2) (X ^ 2) (2 * r + K + 1) - qPoch (X ^ 2) (X ^ 2) K := by
    rw [show 2 * r + K + 1 = K + (2 * r + 1) by omega, qPoch_add, ← pow_mul, ← pow_add,
      show 2 + 2 * K = 2 * K + 2 by omega]
    have hm := mod_mul_left (qPoch (X ^ 2) (X ^ 2) K)
      (qPoch_mod_one (X ^ 2) (X_pow_dvd_pow (by omega : K ≤ 2 * K + 2)) (2 * r + 1))
    rwa [mul_one] at hm
  let D : PowerSeries ℚ :=
    (qPoch (X ^ 4) (X ^ 2) (2 * r) * qPoch (X ^ (4 * r + 4)) (X ^ 2) K) *
      qPoch X (X ^ 2) K * (1 - X ^ (2 * r + 1))
  have h4r_ne : constantCoeff (qPoch (X ^ 4 : PowerSeries ℚ) (X ^ 2) (2 * r)) ≠ 0 :=
    constantCoeff_qPoch_ne_zero (X_dvd_pow (by omega : 1 ≤ 4)) (2 * r)
  have h4K_ne : constantCoeff (qPoch (X ^ (4 * r + 4) : PowerSeries ℚ) (X ^ 2) K) ≠ 0 :=
    constantCoeff_qPoch_ne_zero (X_dvd_pow (by omega : 1 ≤ 4 * r + 4)) K
  have hXK_ne : constantCoeff (qPoch (X : PowerSeries ℚ) (X ^ 2) K) ≠ 0 :=
    constantCoeff_qPoch_ne_zero (dvd_rfl : (X : PowerSeries ℚ) ∣ X) K
  have h2r1_ne : constantCoeff (1 - X ^ (2 * r + 1) : PowerSeries ℚ) ≠ 0 := by
    rw [constantCoeff_one_sub (X_dvd_pow (by omega : 1 ≤ 2 * r + 1))]
    exact one_ne_zero
  have hD_ne : constantCoeff D ≠ 0 := by
    simp [D, map_mul, h4r_ne, h4K_ne, hXK_ne]
  have hclear : (X : PowerSeries ℚ) ^ K ∣
      D * (qPoch (X ^ 2) (X ^ 2) r * qPoch X (X ^ 2) r * (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
        (X ^ r * (qPoch (X ^ (2 * r + 2)) (X ^ 2) K * qPoch (X ^ (2 * r + 3)) (X ^ 2) K *
          (qPoch (X ^ (4 * r + 4)) (X ^ 2) K * qPoch X (X ^ 2) K)⁻¹))) -
      D * ((1 - X ^ 2) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r) := by
    have hL : D * (qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) r * qPoch X (X ^ 2) r *
        (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
        (X ^ r * (qPoch (X ^ (2 * r + 2)) (X ^ 2) K * qPoch (X ^ (2 * r + 3)) (X ^ 2) K *
          (qPoch (X ^ (4 * r + 4)) (X ^ 2) K * qPoch X (X ^ 2) K)⁻¹))) =
        X ^ r * (qPoch (X ^ 2) (X ^ 2) (r + K) * qPoch X (X ^ 2) (r + 1 + K)) := by
      have hcancel1 : (qPoch (X ^ 4 : PowerSeries ℚ) (X ^ 2) (2 * r) *
          (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹) = 1 :=
        PowerSeries.mul_inv_cancel _ h4r_ne
      have hcancel2 : (qPoch (X ^ (4 * r + 4) : PowerSeries ℚ) (X ^ 2) K *
          (qPoch (X ^ (4 * r + 4)) (X ^ 2) K)⁻¹) = 1 :=
        PowerSeries.mul_inv_cancel _ h4K_ne
      have hcancel3 : (qPoch (X : PowerSeries ℚ) (X ^ 2) K * (qPoch X (X ^ 2) K)⁻¹) = 1 :=
        PowerSeries.mul_inv_cancel _ hXK_ne
      rw [PowerSeries.mul_inv_rev]
      have hassoc :
          D * (qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) r * qPoch X (X ^ 2) r *
            (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
            (X ^ r * (qPoch (X ^ (2 * r + 2)) (X ^ 2) K * qPoch (X ^ (2 * r + 3)) (X ^ 2) K *
              ((qPoch X (X ^ 2) K)⁻¹ * (qPoch (X ^ (4 * r + 4)) (X ^ 2) K)⁻¹)))) =
          (qPoch (X ^ 4) (X ^ 2) (2 * r) * (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹) *
            (qPoch (X ^ (4 * r + 4)) (X ^ 2) K * (qPoch (X ^ (4 * r + 4)) (X ^ 2) K)⁻¹) *
            (qPoch X (X ^ 2) K * (qPoch X (X ^ 2) K)⁻¹) *
            (X ^ r * ((qPoch (X ^ 2) (X ^ 2) r * qPoch (X ^ (2 * r + 2)) (X ^ 2) K) *
              (qPoch X (X ^ 2) r * qPoch (X ^ (2 * r + 3)) (X ^ 2) K *
                (1 - X ^ (2 * r + 1))))) := by
        dsimp only [D]
        ring
      rw [hassoc, hcancel1, hcancel2, hcancel3, one_mul, one_mul, one_mul, hA1, hA2]
    have hR : D * ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r) =
        X ^ r * (qPoch (X ^ 2) (X ^ 2) (2 * r + K + 1) * qPoch X (X ^ 2) K) := by
      have hcancel : (1 - X ^ (2 * r + 1) : PowerSeries ℚ) * (1 - X ^ (2 * r + 1))⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ h2r1_ne
      have hassoc :
          D * ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r) =
          ((1 - X ^ (2 * r + 1)) * (1 - X ^ (2 * r + 1))⁻¹) *
            (X ^ r * ((qPoch (X ^ 4) (X ^ 2) (2 * r) * qPoch (X ^ (4 * r + 4)) (X ^ 2) K *
              (1 - X ^ 2)) * qPoch X (X ^ 2) K)) := by
        dsimp only [D]
        ring
      rw [hassoc, hcancel, one_mul, hA3]
    rw [hL, hR]
    have hm1 := mod_mul hmodA1 hmodA2
    have hm2 := mod_mul_right (qPoch X (X ^ 2) K) (mod_symm hmodA3)
    exact mod_mul_left (X ^ r) (mod_trans hm1 hm2)
  exact mod_cancel_unit hD_ne hclear

private lemma bailey_inner_sum_mod (k r : ℕ) (hr : r ≤ k) :
    (X : PowerSeries ℚ) ^ (k + 1) ∣
      (∑ n ∈ Finset.Ico r (k + 1),
        qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) n * qPoch X (X ^ 2) n * X ^ n *
          (qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) (n - r) *
            qPoch (X ^ 4 : PowerSeries ℚ) (X ^ 2) (n + r))⁻¹) -
      (1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r := by
  let K := k + 1
  have hIco := bailey_hIco r K
  have htrunc := bailey_htrunc K r (by omega)
  have hgauss := gauss_2phi1_mod K (X_dvd_pow (by omega : 1 ≤ 2 * r + 2))
    (X_dvd_pow (by omega : 1 ≤ 2 * r + 1)) (X_dvd_pow (by omega : 1 ≤ 2))
    (dvd_rfl : (X : PowerSeries ℚ) ∣ X)
  have hmul_eq : (X ^ (2 * r + 2) : PowerSeries ℚ) * X ^ (2 * r + 1) * X = X ^ (4 * r + 4) := by
    rw [← pow_add, ← pow_succ, show 2 * r + 2 + (2 * r + 1) + 1 = 4 * r + 4 by omega]
  have hBZ : (X ^ (2 * r + 1) : PowerSeries ℚ) * X = X ^ (2 * r + 2) := by
    rw [← pow_succ]
  have hAZ : (X ^ (2 * r + 2) : PowerSeries ℚ) * X = X ^ (2 * r + 3) := by
    rw [← pow_succ]
  rw [hmul_eq, hBZ, hAZ] at hgauss
  have hstep_g := mod_trans htrunc (mod_mul_left (X ^ r) hgauss)
  have hpref := mod_mul_left
    (qPoch (X ^ 2) (X ^ 2) r * qPoch X (X ^ 2) r * (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹) hstep_g
  have hIco' :
      qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) r * qPoch X (X ^ 2) r *
          (qPoch (X ^ 4) (X ^ 2) (2 * r))⁻¹ *
        (X ^ r * ∑ m ∈ Finset.range (K - r),
          qPoch (X ^ (2 * r + 2)) (X ^ 2) m * qPoch (X ^ (2 * r + 1)) (X ^ 2) m *
            (qPoch (X ^ 2) (X ^ 2) m * qPoch (X ^ (4 * r + 4)) (X ^ 2) m)⁻¹ * X ^ m) =
      ∑ n ∈ Finset.Ico r K,
        qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) n * qPoch X (X ^ 2) n * X ^ n *
          (qPoch (X ^ 2) (X ^ 2) (n - r) * qPoch (X ^ 4) (X ^ 2) (n + r))⁻¹ := by
    rw [← mul_assoc, ← hIco]
  rw [hIco'] at hpref
  exact mod_trans hpref (bailey_hrat2 K r)

end ModularGauss

section QBinomialIdentity

private def qbin {R : Type*} [CommRing R] (Q : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | i + 1, j + 1 => qbin Q i j + Q ^ (j + 1) * qbin Q i (j + 1)

private lemma qbin_zero_right {R : Type*} [CommRing R] (Q : R) (N : ℕ) : qbin Q N 0 = 1 := by
  cases N <;> rfl

private lemma qbin_eq_zero_of_lt {R : Type*} [CommRing R] (Q : R) {N k : ℕ} (hk : N < k) :
    qbin Q N k = 0 := by
  induction N generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ N ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [qbin]
      rw [ih (by omega), ih (by omega), mul_zero, add_zero]

private lemma qbin_self {R : Type*} [CommRing R] (Q : R) (N : ℕ) : qbin Q N N = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [qbin, ih, qbin_eq_zero_of_lt Q (Nat.lt_succ_self N), mul_zero, add_zero]

private lemma qbin_rule_B {R : Type*} [CommRing R] (Q : R) (N : ℕ) :
    ∀ k ≤ N, qbin Q (N + 1) (k + 1) = Q ^ (N - k) * qbin Q N k + qbin Q N (k + 1) := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qbin]
  | succ N ih =>
    intro k hk
    cases k with
    | zero =>
      have h0 := ih 0 (Nat.zero_le N)
      simp only [Nat.sub_zero, qbin_zero_right, mul_one] at h0 ⊢
      conv_lhs => rw [qbin, qbin_zero_right, h0]
      conv_rhs => rw [qbin, qbin_zero_right]
      rw [pow_succ]
      ring
    | succ k =>
      by_cases hkN : k + 1 ≤ N
      · conv_lhs => rw [qbin, ih k (by omega), ih (k + 1) hkN]
        have heq1 : N - k = N - (k + 1) + 1 := by omega
        have heq2 : N + 1 - (k + 1) = N - k := by omega
        rw [heq2]
        conv_rhs =>
          arg 1; arg 2; rw [qbin]
        conv_rhs =>
          arg 2; rw [qbin]
        calc
          (Q ^ (N - k) * qbin Q N k + qbin Q N (k + 1)) +
              Q ^ (k + 1 + 1) * (Q ^ (N - (k + 1)) * qbin Q N (k + 1) + qbin Q N (k + 1 + 1))
              = Q ^ (N - k) * qbin Q N k +
                Q ^ (N - k) * Q ^ (k + 1) * qbin Q N (k + 1) + qbin Q N (k + 1) +
                Q ^ (k + 1 + 1) * qbin Q N (k + 1 + 1) := by
                  rw [heq1, pow_succ]
                  ring
          _ = Q ^ (N - k) * (qbin Q N k + Q ^ (k + 1) * qbin Q N (k + 1)) +
                (qbin Q N (k + 1) + Q ^ (k + 1 + 1) * qbin Q N (k + 1 + 1)) := by ring
      · have hkeq : k = N := by omega
        subst hkeq
        simp [qbin_self, qbin_eq_zero_of_lt]

private lemma qbin_symm {R : Type*} [CommRing R] (Q : R) (N : ℕ) :
    ∀ k ≤ N, qbin Q N (N - k) = qbin Q N k := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ N ih =>
    intro k hk
    cases k with
    | zero => simp [qbin_zero_right, qbin_self]
    | succ k =>
      by_cases hkN : k + 1 = N + 1
      · rw [hkN, Nat.sub_self, qbin_zero_right, qbin_self]
      · have hklt : k < N := by omega
        have hsub : N + 1 - (k + 1) = (N - k - 1) + 1 := by omega
        rw [hsub, qbin_rule_B Q N (N - k - 1) (by omega), qbin,
          show N - (N - k - 1) = k + 1 by omega,
          show N - k - 1 + 1 = N - k by omega,
          ih k (by omega),
          show N - k - 1 = N - (k + 1) by omega,
          ih (k + 1) (by omega), add_comm]

private lemma qbin_mul_qPoch {R : Type*} [CommRing R] (Q : R) (N : ℕ) :
    ∀ k ≤ N, qbin Q N k * qPoch Q Q k * qPoch Q Q (N - k) = qPoch Q Q N := by
  induction N with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [qbin, qPoch_zero]
  | succ N ih =>
    intro k hk
    cases k with
    | zero => simp [qbin_zero_right, qPoch_zero]
    | succ k =>
      by_cases hkN : k + 1 = N + 1
      · rw [hkN, Nat.sub_self, qbin_self, qPoch_zero, one_mul, mul_one]
      · have hklt : k + 1 ≤ N := by omega
        simp only [qbin, add_mul]
        have hsub1 : N + 1 - (k + 1) = N - k := by omega
        have hsub2 : N - k = (N - (k + 1)) + 1 := by omega
        rw [hsub1]
        have h1 : qbin Q N k * qPoch Q Q (k + 1) * qPoch Q Q (N - k) =
            (1 - Q ^ (k + 1)) * qPoch Q Q N := by
          rw [qPoch_succ, ← pow_succ']
          calc
            qbin Q N k * (qPoch Q Q k * (1 - Q ^ (k + 1))) * qPoch Q Q (N - k)
                = (1 - Q ^ (k + 1)) * (qbin Q N k * qPoch Q Q k * qPoch Q Q (N - k)) := by ring
            _ = (1 - Q ^ (k + 1)) * qPoch Q Q N := by rw [ih k (by omega)]
        have h2 : Q ^ (k + 1) * qbin Q N (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (N - k) =
            Q ^ (k + 1) * (1 - Q ^ (N - k)) * qPoch Q Q N := by
          have hpN : qPoch Q Q (N - k) = qPoch Q Q (N - (k + 1)) * (1 - Q ^ (N - k)) := by
            rw [hsub2, qPoch_succ, ← pow_succ', ← hsub2]
          rw [hpN]
          calc
            Q ^ (k + 1) * qbin Q N (k + 1) * qPoch Q Q (k + 1) *
                (qPoch Q Q (N - (k + 1)) * (1 - Q ^ (N - k)))
                = Q ^ (k + 1) * (1 - Q ^ (N - k)) *
                    (qbin Q N (k + 1) * qPoch Q Q (k + 1) * qPoch Q Q (N - (k + 1))) := by ring
            _ = Q ^ (k + 1) * (1 - Q ^ (N - k)) * qPoch Q Q N := by rw [ih (k + 1) hklt]
        rw [h1, h2, qPoch_succ, ← pow_succ']
        have hpow : Q ^ (k + 1) * Q ^ (N - k) = Q ^ (N + 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          (1 - Q ^ (k + 1)) * qPoch Q Q N + Q ^ (k + 1) * (1 - Q ^ (N - k)) * qPoch Q Q N
              = (1 - Q ^ (k + 1) + Q ^ (k + 1) - Q ^ (k + 1) * Q ^ (N - k)) * qPoch Q Q N := by ring
          _ = qPoch Q Q N * (1 - Q ^ (N + 1)) := by
                rw [hpow]
                ring

private def qbinZ {R : Type*} [CommRing R] (Q : R) (N : ℕ) (k : ℤ) : R :=
  if 0 ≤ k then qbin Q N k.toNat else 0

private lemma qbinZ_of_neg {R : Type*} [CommRing R] (Q : R) (N : ℕ) {k : ℤ} (hk : k < 0) :
    qbinZ Q N k = 0 := by
  simp [qbinZ, show ¬(0 ≤ k) by omega]

private lemma qbinZ_of_gt {R : Type*} [CommRing R] (Q : R) (N : ℕ) {k : ℤ} (hk : (N : ℤ) < k) :
    qbinZ Q N k = 0 := by
  simp only [qbinZ]
  split_ifs with h0
  · exact qbin_eq_zero_of_lt Q (by omega)
  · rfl

private lemma qbinZ_symm {R : Type*} [CommRing R] (Q : R) (N : ℕ) (k : ℤ) :
    qbinZ Q N ((N : ℤ) - k) = qbinZ Q N k := by
  by_cases h0 : 0 ≤ k
  · by_cases hN : k ≤ N
    · simp only [qbinZ, show 0 ≤ (N : ℤ) - k by omega, h0, ↓reduceIte]
      rw [show ((N : ℤ) - k).toNat = N - k.toNat by omega]
      exact qbin_symm Q N k.toNat (by omega)
    · rw [qbinZ_of_neg Q N (by omega), qbinZ_of_gt Q N (by omega)]
  · rw [qbinZ_of_gt Q N (by omega), qbinZ_of_neg Q N (by omega)]

private lemma qbinZ_rule_A {R : Type*} [CommRing R] (Q : R) (N : ℕ) (k : ℤ) :
    qbinZ Q (N + 1) k = qbinZ Q N (k - 1) + Q ^ k.toNat * qbinZ Q N k := by
  by_cases hk0 : k < 0
  · rw [qbinZ_of_neg Q (N + 1) hk0, qbinZ_of_neg Q N (by omega), qbinZ_of_neg Q N hk0]
    ring
  · by_cases hk00 : k = 0
    · subst hk00
      simp only [qbinZ, le_refl, ↓reduceIte, Int.toNat_zero, qbin_zero_right, pow_zero, one_mul]
      rw [show (0 : ℤ) - 1 = -1 by omega, if_neg (by omega : ¬(0 ≤ (-1 : ℤ)))]
      simp
    · have hkpos : 1 ≤ k := by omega
      have hkm : 0 ≤ k - 1 := by omega
      simp only [qbinZ, show 0 ≤ k by omega, hkm, ↓reduceIte]
      have hk_eq : k.toNat = (k - 1).toNat + 1 := by omega
      rw [hk_eq, qbin]

private lemma qbinZ_rule_B {R : Type*} [CommRing R] (Q : R) (N : ℕ) (k : ℤ) :
    qbinZ Q (N + 1) k = Q ^ ((N : ℤ) + 1 - k).toNat * qbinZ Q N (k - 1) + qbinZ Q N k := by
  have h1 := qbinZ_rule_A Q N ((N : ℤ) + 1 - k)
  have hs1 : qbinZ Q (N + 1) ((N : ℤ) + 1 - k) = qbinZ Q (N + 1) k := by
    simpa [Nat.cast_add, Nat.cast_one] using qbinZ_symm Q (N + 1) k
  have hs2 : qbinZ Q N ((N : ℤ) + 1 - k - 1) = qbinZ Q N k := by
    rw [show (N : ℤ) + 1 - k - 1 = (N : ℤ) - k by omega]
    exact qbinZ_symm Q N k
  have hs3 : qbinZ Q N ((N : ℤ) + 1 - k) = qbinZ Q N (k - 1) := by
    rw [show (N : ℤ) + 1 - k = (N : ℤ) - (k - 1) by omega]
    exact qbinZ_symm Q N (k - 1)
  rw [hs1, hs2, hs3] at h1
  rw [h1, add_comm]

private lemma sum_Icc_neg {R : Type*} [AddCommMonoid R] (M : ℤ) (f : ℤ → R) :
    ∑ j ∈ Finset.Icc (-M) M, f (-j) = ∑ j ∈ Finset.Icc (-M) M, f j := by
  refine Finset.sum_nbij' (fun j => -j) (fun j => -j) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j _; omega
  · intro j _; omega
  · intro j _; rfl

private lemma sum_Icc_neg_sub_one {R : Type*} [AddCommMonoid R] (M : ℤ) (hM : 0 ≤ M)
    (f : ℤ → R) (h1 : f M = 0) (h2 : f (-M - 1) = 0) :
    ∑ j ∈ Finset.Icc (-M) M, f (-j - 1) = ∑ j ∈ Finset.Icc (-M) M, f j := by
  have hsplit : Finset.Icc (-M) M = insert M (Finset.Icc (-M) (M - 1)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hmem : M ∉ Finset.Icc (-M) (M - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hmem, Finset.sum_insert hmem, h1, h2, zero_add, zero_add]
  refine Finset.sum_nbij' (fun j => -j - 1) (fun j => -j - 1) ?_ ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro j _; omega
  · intro j _; omega
  · intro j _; rfl

private noncomputable def E_sum {R : Type*} [CommRing R] (Q : R) (N : ℕ) (m M : ℤ) : R :=
  ∑ j ∈ Finset.Icc (-M) M,
    (qbinZ Q N (m - 3 * j) * Q ^ (6 * j * j + j).toNat -
      qbinZ Q N (m - 3 * j - 1) * Q ^ (6 * j * j + 5 * j + 1).toNat)

private noncomputable def O_odd_sum {R : Type*} [CommRing R] (Q : R) (n : ℕ) (M : ℤ) : R :=
  ∑ j ∈ Finset.Icc (-M) M,
    (qbinZ Q (2 * n + 1) ((n : ℤ) - 3 * j) - qbinZ Q (2 * n + 1) ((n : ℤ) - 3 * j - 1)) *
      Q ^ (6 * j * j + 4 * j).toNat

private lemma E_sum_even_succ {R : Type*} [CommRing R] (Q : R) (n : ℕ) (M : ℤ)
    (_hM : (2 * n : ℤ) + 4 ≤ M) :
    E_sum Q (2 * (n + 1)) (n + 1) M = E_sum Q (2 * n + 1) n M := by
  have hsplit : E_sum Q (2 * (n + 1)) (n + 1) M =
      E_sum Q (2 * n + 1) n M +
      ∑ j ∈ Finset.Icc (-M) M,
        (qbinZ Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j) *
          Q ^ (((n : ℤ) + 1 - 3 * j).toNat + (6 * j * j + j).toNat) -
         qbinZ Q (2 * n + 1) ((n : ℤ) - 3 * j) *
          Q ^ (((n : ℤ) - 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat)) := by
    simp only [E_sum, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (n : ℤ) + 1 - 3 * j - 1 = (n : ℤ) - 3 * j by omega]
    rw [qbinZ_rule_A Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j),
      qbinZ_rule_A Q (2 * n + 1) ((n : ℤ) - 3 * j)]
    rw [show (n : ℤ) + 1 - 3 * j - 1 = (n : ℤ) - 3 * j by omega, pow_add, pow_add]
    ring
  have hzero :
      (∑ j ∈ Finset.Icc (-M) M,
        qbinZ Q (2 * n + 1) ((n : ℤ) - 3 * j) *
          Q ^ (((n : ℤ) - 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat)) =
      ∑ j ∈ Finset.Icc (-M) M,
        qbinZ Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j) *
          Q ^ (((n : ℤ) + 1 - 3 * j).toNat + (6 * j * j + j).toNat) := by
    rw [← sum_Icc_neg M]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : 0 ≤ (n : ℤ) + 3 * j ∧ (n : ℤ) + 3 * j ≤ 2 * n + 1
    · have hj1 : 0 ≤ (n : ℤ) + 1 - 3 * j := by omega
      have hsymm : qbinZ Q (2 * n + 1) ((n : ℤ) - 3 * (-j)) =
          qbinZ Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j) := by
        rw [show (n : ℤ) - 3 * (-j) = (2 * n + 1 : ℕ) - ((n : ℤ) + 1 - 3 * j) by omega]
        exact qbinZ_symm Q (2 * n + 1) _
      have hexp :
          ((n : ℤ) - 3 * (-j)).toNat + (6 * (-j) * (-j) + 5 * (-j) + 1).toNat =
          ((n : ℤ) + 1 - 3 * j).toNat + (6 * j * j + j).toNat := by
        have hlin : 6 * (-j) * (-j) + 5 * (-j) + 1 = 6 * j * j + j - 6 * j + 1 := by ring
        have hp1 : 0 ≤ 6 * (-j) * (-j) + 5 * (-j) + 1 := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        have hp2 : 0 ≤ 6 * j * j + j := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        rw [hlin] at hp1 ⊢
        omega
      rw [hsymm, hexp]
    · have h0a : qbinZ Q (2 * n + 1) ((n : ℤ) - 3 * (-j)) = 0 := by
        have hlt_or_gt : (n : ℤ) + 3 * j < 0 ∨ (2 * n + 1 : ℤ) < (n : ℤ) + 3 * j := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact qbinZ_of_neg Q (2 * n + 1) (by omega)
        · exact qbinZ_of_gt Q (2 * n + 1) (by omega)
      have h0b : qbinZ Q (2 * n + 1) ((n : ℤ) + 1 - 3 * j) = 0 := by
        have hlt_or_gt : (n : ℤ) + 3 * j < 0 ∨ (2 * n + 1 : ℤ) < (n : ℤ) + 3 * j := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact qbinZ_of_gt Q (2 * n + 1) (by omega)
        · exact qbinZ_of_neg Q (2 * n + 1) (by omega)
      rw [h0a, h0b, zero_mul, zero_mul]
  rw [hsplit, Finset.sum_sub_distrib, hzero, sub_self, add_zero]

private lemma E_sum_odd_eq_even {R : Type*} [CommRing R] (Q : R) (n : ℕ) (M : ℤ)
    (hM : (2 * n : ℤ) + 4 ≤ M) :
    E_sum Q (2 * n + 1) n M = E_sum Q (2 * n) n M := by
  have hsplit : E_sum Q (2 * n + 1) n M =
      E_sum Q (2 * n) n M +
      ∑ j ∈ Finset.Icc (-M) M,
        (qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 1) *
          Q ^ (((n : ℤ) + 1 + 3 * j).toNat + (6 * j * j + j).toNat) -
         qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) *
          Q ^ (((n : ℤ) + 2 + 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat)) := by
    simp only [E_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qbinZ_rule_B Q (2 * n) ((n : ℤ) - 3 * j),
      qbinZ_rule_B Q (2 * n) ((n : ℤ) - 3 * j - 1)]
    have heq1 : ((2 * n : ℕ) : ℤ) + 1 - ((n : ℤ) - 3 * j) = (n : ℤ) + 1 + 3 * j := by omega
    have heq2 : ((2 * n : ℕ) : ℤ) + 1 - ((n : ℤ) - 3 * j - 1) = (n : ℤ) + 2 + 3 * j := by omega
    have heq3 : (n : ℤ) - 3 * j - 1 - 1 = (n : ℤ) - 3 * j - 2 := by omega
    rw [heq1, heq2, heq3, pow_add, pow_add]
    ring
  have hzero :
      (∑ j ∈ Finset.Icc (-M) M,
        qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) *
          Q ^ (((n : ℤ) + 2 + 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat)) =
      ∑ j ∈ Finset.Icc (-M) M,
        qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 1) *
          Q ^ (((n : ℤ) + 1 + 3 * j).toNat + (6 * j * j + j).toNat) := by
    let g : ℤ → R := fun j =>
      qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 1) *
        Q ^ (((n : ℤ) + 1 + 3 * j).toNat + (6 * j * j + j).toNat)
    have hb1 : g M = 0 := by
      dsimp only [g]
      rw [qbinZ_of_neg Q (2 * n) (by omega), zero_mul]
    have hb2 : g (-M - 1) = 0 := by
      dsimp only [g]
      rw [qbinZ_of_gt Q (2 * n) (by omega), zero_mul]
    rw [← sum_Icc_neg_sub_one M (by omega) g hb1 hb2]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    by_cases hj : 0 ≤ (n : ℤ) - 3 * j - 2 ∧ (n : ℤ) - 3 * j - 2 ≤ 2 * n
    · have hj1 : 0 ≤ (n : ℤ) + 2 + 3 * j := by omega
      have hsymm : qbinZ Q (2 * n) ((n : ℤ) - 3 * (-j - 1) - 1) =
          qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) := by
        rw [show (n : ℤ) - 3 * (-j - 1) - 1 = (2 * n : ℕ) - ((n : ℤ) - 3 * j - 2) by omega]
        exact qbinZ_symm Q (2 * n) _
      have hexp :
          ((n : ℤ) + 1 + 3 * (-j - 1)).toNat + (6 * (-j - 1) * (-j - 1) + (-j - 1)).toNat =
          ((n : ℤ) + 2 + 3 * j).toNat + (6 * j * j + 5 * j + 1).toNat := by
        have hlin : 6 * (-j - 1) * (-j - 1) + (-j - 1) = 6 * j * j + 11 * j + 5 := by ring
        have hp1 : 0 ≤ 6 * (-j - 1) * (-j - 1) + (-j - 1) := by
          rcases (by omega : j = -1 ∨ j ≤ -2 ∨ 0 ≤ j) with rfl | h | h <;> nlinarith
        have hp2 : 0 ≤ 6 * j * j + 5 * j + 1 := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        rw [hlin] at hp1 ⊢
        omega
      rw [hsymm, hexp]
    · have h0a : qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) = 0 := by
        have hlt_or_gt : (n : ℤ) - 3 * j - 2 < 0 ∨ (2 * n : ℤ) < (n : ℤ) - 3 * j - 2 := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact qbinZ_of_neg Q (2 * n) hlt
        · exact qbinZ_of_gt Q (2 * n) hgt
      have h0b : qbinZ Q (2 * n) ((n : ℤ) - 3 * (-j - 1) - 1) = 0 := by
        have hlt_or_gt : (n : ℤ) - 3 * j - 2 < 0 ∨ (2 * n : ℤ) < (n : ℤ) - 3 * j - 2 := by omega
        rcases hlt_or_gt with hlt | hgt
        · exact qbinZ_of_gt Q (2 * n) (by omega)
        · exact qbinZ_of_neg Q (2 * n) (by omega)
      rw [h0a, h0b, zero_mul, zero_mul]
  rw [hsplit, Finset.sum_sub_distrib, hzero, sub_self, add_zero]

private lemma E_sum_base {R : Type*} [CommRing R] (Q : R) (M : ℤ) (hM : 4 ≤ M) :
    E_sum Q 0 0 M = 1 := by
  have hzero : ∀ j ∈ Finset.Icc (-M) M, j ≠ 0 →
      qbinZ Q 0 ((0 : ℤ) - 3 * j) * Q ^ (6 * j * j + j).toNat -
        qbinZ Q 0 ((0 : ℤ) - 3 * j - 1) * Q ^ (6 * j * j + 5 * j + 1).toNat = 0 := by
    intro j _ hj
    have h1 : qbinZ Q 0 ((0 : ℤ) - 3 * j) = 0 := by
      have hlt_or_gt : (0 : ℤ) - 3 * j < 0 ∨ (0 : ℤ) < (0 : ℤ) - 3 * j := by omega
      rcases hlt_or_gt with h | h
      · exact qbinZ_of_neg Q 0 h
      · exact qbinZ_of_gt Q 0 h
    have h2 : qbinZ Q 0 ((0 : ℤ) - 3 * j - 1) = 0 := by
      have hlt_or_gt : (0 : ℤ) - 3 * j - 1 < 0 ∨ (0 : ℤ) < (0 : ℤ) - 3 * j - 1 := by omega
      rcases hlt_or_gt with h | h
      · exact qbinZ_of_neg Q 0 h
      · exact qbinZ_of_gt Q 0 h
    rw [h1, h2, zero_mul, zero_mul, sub_zero]
  rw [E_sum, Finset.sum_eq_single (0 : ℤ) hzero (by intro h; simp at h; omega)]
  simp [qbinZ, qbin_zero_right]

private lemma E_sum_even_and_odd {R : Type*} [CommRing R] (Q : R) :
    ∀ n : ℕ, ∀ M : ℤ, (2 * n : ℤ) + 4 ≤ M →
      E_sum Q (2 * n) n M = 1 ∧ E_sum Q (2 * n + 1) n M = 1 := by
  intro n
  induction n with
  | zero =>
    intro M hM
    have hev := E_sum_base Q M (by omega)
    have hodd := E_sum_odd_eq_even Q 0 M (by omega)
    exact ⟨by simpa using hev, by rw [hodd, show 2 * 0 = 0 by omega, Nat.cast_zero, hev]⟩
  | succ n ih =>
    intro M hM
    have hprev := (ih M (by omega)).2
    have hev : E_sum Q (2 * (n + 1)) (n + 1) M = 1 := by
      rw [E_sum_even_succ Q n M (by omega), hprev]
    have hodd : E_sum Q (2 * (n + 1) + 1) (n + 1) M = 1 := by
      rw [← Nat.cast_succ n, E_sum_odd_eq_even Q (n + 1) M (by omega), Nat.cast_succ, hev]
    exact ⟨hev, hodd⟩

private lemma O_odd_sum_eq {R : Type*} [CommRing R] (Q : R) (n : ℕ) (M : ℤ)
    (hM : (2 * n : ℤ) + 4 ≤ M) :
    O_odd_sum Q n M = Q ^ n := by
  have h1 : O_odd_sum Q n M =
      Q ^ n *
        ((∑ j ∈ Finset.Icc (-M) M, qbinZ Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ (6 * j * j + j).toNat) -
         ∑ j ∈ Finset.Icc (-M) M,
          qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ (6 * j * j + 7 * j + 2).toNat) := by
    rw [O_odd_sum, mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [qbinZ_rule_A Q (2 * n) ((n : ℤ) - 3 * j),
      qbinZ_rule_B Q (2 * n) ((n : ℤ) - 3 * j - 1)]
    have heq1 : ((2 * n : ℕ) : ℤ) + 1 - ((n : ℤ) - 3 * j - 1) = (n : ℤ) + 2 + 3 * j := by omega
    have heq2 : (n : ℤ) - 3 * j - 1 - 1 = (n : ℤ) - 3 * j - 2 := by omega
    rw [heq1, heq2]
    have hp_A : qbinZ Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ ((n : ℤ) - 3 * j).toNat *
        Q ^ (6 * j * j + 4 * j).toNat =
        Q ^ n * (qbinZ Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ (6 * j * j + j).toNat) := by
      by_cases hj : 0 ≤ (n : ℤ) - 3 * j
      · have hpj : 0 ≤ 6 * j * j + 4 * j := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        have hpj2 : 0 ≤ 6 * j * j + j := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        calc
          qbinZ Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ ((n : ℤ) - 3 * j).toNat *
              Q ^ (6 * j * j + 4 * j).toNat
              = qbinZ Q (2 * n) ((n : ℤ) - 3 * j) *
                  Q ^ (((n : ℤ) - 3 * j).toNat + (6 * j * j + 4 * j).toNat) := by
                rw [mul_assoc, ← pow_add]
          _ = qbinZ Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ (n + (6 * j * j + j).toNat) := by
              congr 2; omega
          _ = Q ^ n * (qbinZ Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ (6 * j * j + j).toNat) := by
              rw [pow_add]; ring
      · rw [qbinZ_of_neg Q (2 * n) (by omega), zero_mul, zero_mul, zero_mul, mul_zero]
    have hp_B : qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ ((n : ℤ) + 2 + 3 * j).toNat *
        Q ^ (6 * j * j + 4 * j).toNat =
        Q ^ n * (qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ (6 * j * j + 7 * j + 2).toNat) := by
      by_cases hj : 0 ≤ (n : ℤ) - 3 * j - 2 ∧ (n : ℤ) - 3 * j - 2 ≤ 2 * n
      · have hpj : 0 ≤ 6 * j * j + 4 * j := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        have hpj2 : 0 ≤ 6 * j * j + 7 * j + 2 := by
          rcases (by omega : j = 0 ∨ j ≤ -1 ∨ 1 ≤ j) with rfl | h | h <;> nlinarith
        calc
          qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ ((n : ℤ) + 2 + 3 * j).toNat *
              Q ^ (6 * j * j + 4 * j).toNat
              = qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) *
                  Q ^ (((n : ℤ) + 2 + 3 * j).toNat + (6 * j * j + 4 * j).toNat) := by
                rw [mul_assoc, ← pow_add]
          _ = qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ (n + (6 * j * j + 7 * j + 2).toNat) := by
              congr 2; omega
          _ = Q ^ n * (qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) *
                Q ^ (6 * j * j + 7 * j + 2).toNat) := by
              rw [pow_add]; ring
      · have h0 : qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) = 0 := by
          have hlt_or_gt : (n : ℤ) - 3 * j - 2 < 0 ∨ (2 * n : ℤ) < (n : ℤ) - 3 * j - 2 := by omega
          rcases hlt_or_gt with h | h
          · exact qbinZ_of_neg Q (2 * n) h
          · exact qbinZ_of_gt Q (2 * n) h
        rw [h0, zero_mul, zero_mul, zero_mul, mul_zero]
    calc
      (qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 1) + Q ^ ((n : ℤ) - 3 * j).toNat *
            qbinZ Q (2 * n) ((n : ℤ) - 3 * j) -
          (Q ^ ((n : ℤ) + 2 + 3 * j).toNat * qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) +
            qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 1))) *
          Q ^ (6 * j * j + 4 * j).toNat
          = qbinZ Q (2 * n) ((n : ℤ) - 3 * j) * Q ^ ((n : ℤ) - 3 * j).toNat *
              Q ^ (6 * j * j + 4 * j).toNat -
            qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ ((n : ℤ) + 2 + 3 * j).toNat *
              Q ^ (6 * j * j + 4 * j).toNat := by ring
      _ = _ := by rw [hp_A, hp_B]
  have h2 :
      (∑ j ∈ Finset.Icc (-M) M,
        qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) * Q ^ (6 * j * j + 7 * j + 2).toNat) =
      ∑ j ∈ Finset.Icc (-M) M,
        qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 1) * Q ^ (6 * j * j + 5 * j + 1).toNat := by
    let g : ℤ → R := fun j =>
      qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 1) * Q ^ (6 * j * j + 5 * j + 1).toNat
    have hb1 : g M = 0 := by
      dsimp only [g]
      rw [qbinZ_of_neg Q (2 * n) (by omega), zero_mul]
    have hb2 : g (-M - 1) = 0 := by
      dsimp only [g]
      rw [qbinZ_of_gt Q (2 * n) (by omega), zero_mul]
    rw [← sum_Icc_neg_sub_one M (by omega) g hb1 hb2]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    have hsymm : qbinZ Q (2 * n) ((n : ℤ) - 3 * (-j - 1) - 1) =
        qbinZ Q (2 * n) ((n : ℤ) - 3 * j - 2) := by
      rw [show (n : ℤ) - 3 * (-j - 1) - 1 = (2 * n : ℕ) - ((n : ℤ) - 3 * j - 2) by omega]
      exact qbinZ_symm Q (2 * n) _
    have hexp : (6 * (-j - 1) * (-j - 1) + 5 * (-j - 1) + 1).toNat =
        (6 * j * j + 7 * j + 2).toNat := by
      congr 1
      ring
    rw [hsymm, hexp]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  have hev := (E_sum_even_and_odd Q n M hM).1
  rw [E_sum] at hev
  rw [hev, mul_one]

private noncomputable def A_poly (r : ℕ) : PowerSeries ℚ :=
  let j := r / 3
  if r % 3 = 0 then
    X ^ (12 * j ^ 2 + 2 * j) * (1 - X ^ (6 * j + 1))
  else if r % 3 = 1 then
    X ^ (12 * j ^ 2 + 8 * j + 1) * (1 - X ^ (2 * j + 1)) * (1 - X ^ (6 * j + 3))
  else
    -(X ^ (12 * j ^ 2 + 16 * j + 5) * (1 - X ^ (6 * j + 5)))

private lemma A_poly_zero_mod (j : ℕ) :
    A_poly (3 * j) = X ^ (12 * j ^ 2 + 2 * j) * (1 - X ^ (6 * j + 1)) := by
  simp [A_poly, Nat.mul_div_right _ (by omega : 0 < 3), Nat.mul_mod_right]

private lemma A_poly_one_mod (j : ℕ) :
    A_poly (3 * j + 1) =
      X ^ (12 * j ^ 2 + 8 * j + 1) * (1 - X ^ (2 * j + 1)) * (1 - X ^ (6 * j + 3)) := by
  have hd : (3 * j + 1) / 3 = j := by omega
  have hm : (3 * j + 1) % 3 = 1 := by omega
  simp [A_poly, hd, hm]

private lemma A_poly_two_mod (j : ℕ) :
    A_poly (3 * j + 2) = -(X ^ (12 * j ^ 2 + 16 * j + 5) * (1 - X ^ (6 * j + 5))) := by
  have hd : (3 * j + 2) / 3 = j := by omega
  have hm : (3 * j + 2) % 3 = 2 := by omega
  simp [A_poly, hd, hm]

private lemma sum_range_three_mul {R : Type*} [AddCommMonoid R] (K : ℕ) (f : ℕ → R) :
    ∑ r ∈ Finset.range (3 * K), f r =
      ∑ j ∈ Finset.range K, (f (3 * j) + f (3 * j + 1) + f (3 * j + 2)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 3 * (K + 1) = 3 * K + 3 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    abel

private lemma sum_Icc_neg_pos {R : Type*} [AddCommMonoid R] (K : ℕ) (f : ℤ → R) :
    ∑ j ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), f j =
      (∑ m ∈ Finset.range K, (f m + f (-1 - m))) + f K := by
  have hsplit : Finset.Icc (-(K : ℤ)) (K : ℤ) =
      insert (K : ℤ) (Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1)) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hm : (K : ℤ) ∉ Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1) := by
    simp only [Finset.mem_Icc]
    omega
  have hinner : ∑ j ∈ Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1), f j =
      ∑ m ∈ Finset.range K, (f m + f (-1 - m)) := by
    clear hsplit hm
    induction K with
    | zero => simp
    | succ K ih =>
      have hs : Finset.Icc (-(↑(K + 1) : ℤ)) ((↑(K + 1) : ℤ) - 1) =
          insert (K : ℤ) (insert (-(K : ℤ) - 1) (Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1))) := by
        ext j
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hma : (K : ℤ) ∉ insert (-(K : ℤ) - 1) (Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hmb : -(K : ℤ) - 1 ∉ Finset.Icc (-(K : ℤ)) ((K : ℤ) - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hs, Finset.sum_insert hma, Finset.sum_insert hmb, ih, Finset.sum_range_succ]
      rw [show (-1 - (K : ℤ)) = -(K : ℤ) - 1 by omega]
      abel
  rw [hsplit, Finset.sum_insert hm, hinner, add_comm]

private lemma sum_qbin_A_eq (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), qbin (X ^ 2) (2 * n + 1) (n - r) * A_poly r =
      1 - X ^ (2 * n + 1) := by
  let K := 2 * n + 4
  let M : ℤ := K
  have hM : (2 * n : ℤ) + 4 ≤ M := le_rfl
  have hE := (E_sum_even_and_odd (X ^ 2 : PowerSeries ℚ) n M hM).2
  have hO := O_odd_sum_eq (X ^ 2 : PowerSeries ℚ) n M hM
  have hEO : E_sum (X ^ 2 : PowerSeries ℚ) (2 * n + 1) n M -
      X * O_odd_sum (X ^ 2 : PowerSeries ℚ) n M = 1 - X ^ (2 * n + 1) := by
    rw [hE, hO, ← pow_mul, ← pow_succ']
  have hr_ext :
      (∑ r ∈ Finset.range (n + 1), qbin (X ^ 2) (2 * n + 1) (n - r) * A_poly r) =
      ∑ r ∈ Finset.range (3 * K), qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - r) * A_poly r := by
    have hsub : Finset.range (n + 1) ⊆ Finset.range (3 * K) := by
      intro r hr
      rw [Finset.mem_range] at hr ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      simp only [qbinZ, show 0 ≤ (n : ℤ) - r by omega, ↓reduceIte]
      rw [show ((n : ℤ) - r).toNat = n - r by omega]
    · intro r _ hrn
      rw [Finset.mem_range] at hrn
      rw [qbinZ_of_neg _ _ (by omega), zero_mul]
  rw [hr_ext, sum_range_three_mul K]
  have hL :
      E_sum (X ^ 2 : PowerSeries ℚ) (2 * n + 1) n M -
        X * O_odd_sum (X ^ 2 : PowerSeries ℚ) n M =
      ∑ j ∈ Finset.Icc (-M) M,
        (qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * j) *
          ((X ^ 2) ^ (6 * j * j + j).toNat - X * (X ^ 2) ^ (6 * j * j + 4 * j).toNat) +
         qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * j - 1) *
          (X * (X ^ 2) ^ (6 * j * j + 4 * j).toNat - (X ^ 2) ^ (6 * j * j + 5 * j + 1).toNat)) := by
    simp only [E_sum, O_odd_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← hEO, hL, sum_Icc_neg_pos K]
  have hb3 : qbinZ (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - 3 * M) = 0 :=
    qbinZ_of_neg _ _ (by omega)
  have hb4 : qbinZ (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - 3 * M - 1) = 0 :=
    qbinZ_of_neg _ _ (by omega)
  rw [hb3, hb4]
  simp only [zero_mul, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - (3 * j : ℕ)) * A_poly (3 * j) =
      qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * (j : ℤ)) *
        ((X ^ 2) ^ (6 * (j : ℤ) * j + j).toNat -
          X * (X ^ 2) ^ (6 * (j : ℤ) * j + 4 * j).toNat) := by
    rw [A_poly_zero_mod, show (n : ℤ) - (3 * j : ℕ) = (n : ℤ) - 3 * (j : ℤ) by push_cast; ring]
    congr 1
    have hp1 : (6 * (j : ℤ) * j + j).toNat = 6 * j ^ 2 + j := by
      have hsq : 6 * (j : ℤ) * j + j = ((6 * j ^ 2 + j : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp2 : (6 * (j : ℤ) * j + 4 * j).toNat = 6 * j ^ 2 + 4 * j := by
      have hsq : 6 * (j : ℤ) * j + 4 * j = ((6 * j ^ 2 + 4 * j : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    rw [hp1, hp2, ← pow_mul, ← pow_mul, ← pow_succ', mul_sub, mul_one, ← pow_add,
      show 2 * (6 * j ^ 2 + j) = 12 * j ^ 2 + 2 * j by ring,
      show (12 * j ^ 2 + 2 * j) + (6 * j + 1) = 2 * (6 * j ^ 2 + 4 * j) + 1 by ring]
  have h2 : qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - (3 * j + 1 : ℕ)) * A_poly (3 * j + 1) =
      qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * (j : ℤ) - 1) *
        (X * (X ^ 2) ^ (6 * (j : ℤ) * j + 4 * j).toNat -
          (X ^ 2) ^ (6 * (j : ℤ) * j + 5 * j + 1).toNat) +
      qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * (-1 - (j : ℤ)) - 1) *
        (X * (X ^ 2) ^ (6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j)).toNat -
          (X ^ 2) ^ (6 * (-1 - (j : ℤ)) * (-1 - j) + 5 * (-1 - j) + 1).toNat) := by
    have hsymm : qbinZ (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - 3 * (-1 - (j : ℤ)) - 1) =
        qbinZ (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - (3 * j + 1 : ℕ)) := by
      rw [show (n : ℤ) - 3 * (-1 - (j : ℤ)) - 1 = (2 * n + 1 : ℕ) - ((n : ℤ) - (3 * j + 1 : ℕ))
        by omega]
      exact qbinZ_symm _ _ _
    have hidx : (n : ℤ) - 3 * (j : ℤ) - 1 = (n : ℤ) - (3 * j + 1 : ℕ) := by omega
    rw [hsymm, hidx, A_poly_one_mod, ← mul_add]
    congr 1
    have hp1 : (6 * (j : ℤ) * j + 4 * j).toNat = 6 * j ^ 2 + 4 * j := by
      have hsq : 6 * (j : ℤ) * j + 4 * j = ((6 * j ^ 2 + 4 * j : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp2 : (6 * (j : ℤ) * j + 5 * j + 1).toNat = 6 * j ^ 2 + 5 * j + 1 := by
      have hsq : 6 * (j : ℤ) * j + 5 * j + 1 = ((6 * j ^ 2 + 5 * j + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp3 : (6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j)).toNat = 6 * j ^ 2 + 8 * j + 2 := by
      have hsq : 6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j) =
          ((6 * j ^ 2 + 8 * j + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp4 : (6 * (-1 - (j : ℤ)) * (-1 - j) + 5 * (-1 - j) + 1).toNat = 6 * j ^ 2 + 7 * j + 2 := by
      have hsq : 6 * (-1 - (j : ℤ)) * (-1 - j) + 5 * (-1 - j) + 1 =
          ((6 * j ^ 2 + 7 * j + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    rw [hp1, hp2, hp3, hp4, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_succ', ← pow_succ']
    have ha1 : 2 * (6 * j ^ 2 + 4 * j) + 1 = 12 * j ^ 2 + 8 * j + 1 := by ring
    have ha2 : 2 * (6 * j ^ 2 + 5 * j + 1) = 12 * j ^ 2 + 10 * j + 2 := by ring
    have ha3 : 2 * (6 * j ^ 2 + 8 * j + 2) + 1 = 12 * j ^ 2 + 16 * j + 5 := by ring
    have ha4 : 2 * (6 * j ^ 2 + 7 * j + 2) = 12 * j ^ 2 + 14 * j + 4 := by ring
    rw [ha1, ha2, ha3, ha4]
    have hb1 : (12 * j ^ 2 + 8 * j + 1) + (2 * j + 1) = 12 * j ^ 2 + 10 * j + 2 := by ring
    have hb2 : (12 * j ^ 2 + 8 * j + 1) + (6 * j + 3) = 12 * j ^ 2 + 14 * j + 4 := by ring
    have hb3 : (12 * j ^ 2 + 10 * j + 2) + (6 * j + 3) = 12 * j ^ 2 + 16 * j + 5 := by
      ring
    calc
      (X : PowerSeries ℚ) ^ (12 * j ^ 2 + 8 * j + 1) * (1 - X ^ (2 * j + 1)) *
          (1 - X ^ (6 * j + 3))
          = (X : PowerSeries ℚ) ^ (12 * j ^ 2 + 8 * j + 1) -
              X ^ ((12 * j ^ 2 + 8 * j + 1) + (2 * j + 1)) -
              X ^ ((12 * j ^ 2 + 8 * j + 1) + (6 * j + 3)) +
              X ^ ((12 * j ^ 2 + 8 * j + 1) + (2 * j + 1) + (6 * j + 3)) := by
                rw [pow_add, pow_add, pow_add]
                ring
      _ = (X ^ (12 * j ^ 2 + 8 * j + 1) - X ^ (12 * j ^ 2 + 10 * j + 2)) +
            (X ^ (12 * j ^ 2 + 16 * j + 5) - X ^ (12 * j ^ 2 + 14 * j + 4)) := by
              rw [hb1, hb2, hb3]
              ring
  have h3 : qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - (3 * j + 2 : ℕ)) * A_poly (3 * j + 2) =
      qbinZ (X ^ 2) (2 * n + 1) ((n : ℤ) - 3 * (-1 - (j : ℤ))) *
        ((X ^ 2) ^ (6 * (-1 - (j : ℤ)) * (-1 - j) + (-1 - j)).toNat -
          X * (X ^ 2) ^ (6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j)).toNat) := by
    have hsymm : qbinZ (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - 3 * (-1 - (j : ℤ))) =
        qbinZ (X ^ 2 : PowerSeries ℚ) (2 * n + 1) ((n : ℤ) - (3 * j + 2 : ℕ)) := by
      rw [show (n : ℤ) - 3 * (-1 - (j : ℤ)) = (2 * n + 1 : ℕ) - ((n : ℤ) - (3 * j + 2 : ℕ))
        by omega]
      exact qbinZ_symm _ _ _
    rw [hsymm, A_poly_two_mod]
    congr 1
    have hp1 : (6 * (-1 - (j : ℤ)) * (-1 - j) + (-1 - j)).toNat = 6 * j ^ 2 + 11 * j + 5 := by
      have hsq : 6 * (-1 - (j : ℤ)) * (-1 - j) + (-1 - j) =
          ((6 * j ^ 2 + 11 * j + 5 : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    have hp2 : (6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j)).toNat = 6 * j ^ 2 + 8 * j + 2 := by
      have hsq : 6 * (-1 - (j : ℤ)) * (-1 - j) + 4 * (-1 - j) =
          ((6 * j ^ 2 + 8 * j + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hsq, Int.toNat_natCast]
    rw [hp1, hp2, ← pow_mul, ← pow_mul, ← pow_succ']
    have ha1 : 2 * (6 * j ^ 2 + 11 * j + 5) = 12 * j ^ 2 + 22 * j + 10 := by ring
    have ha2 : 2 * (6 * j ^ 2 + 8 * j + 2) + 1 = 12 * j ^ 2 + 16 * j + 5 := by ring
    have ha3 : (12 * j ^ 2 + 16 * j + 5) + (6 * j + 5) = 12 * j ^ 2 + 22 * j + 10 := by ring
    rw [ha1, ha2, mul_sub, mul_one, ← pow_add, ha3]
    ring
  rw [h1, h2, h3]
  ring

end QBinomialIdentity

section BridgeToPartialSum

private noncomputable def alpha' (r : ℕ) : PowerSeries ℚ :=
  A_poly r * (1 - X)⁻¹

private noncomputable def beta' (n : ℕ) : PowerSeries ℚ :=
  ∑ r ∈ Finset.range (n + 1),
    alpha' r * (qPoch (X ^ 2) (X ^ 2) (n - r) * qPoch (X ^ 4) (X ^ 2) (n + r))⁻¹

private lemma beta'_eq (n : ℕ) :
    beta' n = (1 + X) * (qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1))⁻¹ := by
  have h1mq : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by
    rw [constantCoeff_one_sub dvd_rfl]; exact one_ne_zero
  have h1mq2 : constantCoeff (1 - X ^ 2 : PowerSeries ℚ) ≠ 0 := by
    rw [constantCoeff_one_sub (X_dvd_pow (by omega : 1 ≤ 2))]; exact one_ne_zero
  have hq2_2n1 : constantCoeff (qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) (2 * n + 1)) ≠ 0 :=
    constantCoeff_qPoch_ne_zero (X_dvd_pow (by omega : 1 ≤ 2)) (2 * n + 1)
  have hden : constantCoeff (qPoch (X : PowerSeries ℚ) X (2 * n) * qPoch (-X) X (2 * n + 1)) ≠ 0 := by
    rw [map_mul]
    exact mul_ne_zero (constantCoeff_qPoch_ne_zero dvd_rfl _)
      (constantCoeff_qPoch_ne_zero (dvd_neg.mpr dvd_rfl) _)
  have hprod :
      (1 - X : PowerSeries ℚ) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1) * beta' n =
      (1 - X ^ 2) * (1 - X ^ (2 * n + 1)) := by
    rw [beta', Finset.mul_sum, ← sum_qbin_A_eq n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hnr_ne : constantCoeff (qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) (n - r)) ≠ 0 :=
      constantCoeff_qPoch_ne_zero (X_dvd_pow (by omega : 1 ≤ 2)) (n - r)
    have h4nr_ne : constantCoeff (qPoch (X ^ 4 : PowerSeries ℚ) (X ^ 2) (n + r)) ≠ 0 :=
      constantCoeff_qPoch_ne_zero (X_dvd_pow (by omega : 1 ≤ 4)) (n + r)
    have hshift : qPoch (X ^ 2 : PowerSeries ℚ) (X ^ 2) (n + r + 1) =
        (1 - X ^ 2) * qPoch (X ^ 4) (X ^ 2) (n + r) := by
      rw [qPoch_succ_left]
      congr 1
      rw [show (X ^ 2 : PowerSeries ℚ) * X ^ 2 = X ^ 4 by ring]
    have hmulP : qbin (X ^ 2 : PowerSeries ℚ) (2 * n + 1) (n - r) *
        qPoch (X ^ 2) (X ^ 2) (n - r) * qPoch (X ^ 2) (X ^ 2) (n + r + 1) =
        qPoch (X ^ 2) (X ^ 2) (2 * n + 1) := by
      have hqm := qbin_mul_qPoch (X ^ 2 : PowerSeries ℚ) (2 * n + 1) (n - r) (by omega)
      rwa [show 2 * n + 1 - (n - r) = n + r + 1 by omega] at hqm
    calc
      (1 - X : PowerSeries ℚ) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1) *
          (alpha' r * (qPoch (X ^ 2) (X ^ 2) (n - r) * qPoch (X ^ 4) (X ^ 2) (n + r))⁻¹)
          = ((1 - X) * (1 - X)⁻¹) *
            (qPoch (X ^ 2) (X ^ 2) (n - r) * (qPoch (X ^ 2) (X ^ 2) (n - r))⁻¹) *
            (qPoch (X ^ 4) (X ^ 2) (n + r) * (qPoch (X ^ 4) (X ^ 2) (n + r))⁻¹) *
            (qbin (X ^ 2) (2 * n + 1) (n - r) * (1 - X ^ 2) * A_poly r) := by
            rw [← hmulP, hshift, alpha', PowerSeries.mul_inv_rev]
            ring
      _ = (1 - X ^ 2) * (qbin (X ^ 2) (2 * n + 1) (n - r) * A_poly r) := by
            rw [PowerSeries.mul_inv_cancel _ h1mq, PowerSeries.mul_inv_cancel _ hnr_ne,
              PowerSeries.mul_inv_cancel _ h4nr_ne]
            ring
  have hrel :
      (qPoch (X : PowerSeries ℚ) X (2 * n) * qPoch (-X) X (2 * n + 1)) *
          ((1 - X) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1)) * beta' n =
      (qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1)) * ((1 - X ^ 2) * (1 - X ^ (2 * n + 1))) := by
    rw [mul_assoc, hprod]
  have hrhs_eq :
      (qPoch (X : PowerSeries ℚ) X (2 * n) * qPoch (-X) X (2 * n + 1)) *
          ((1 - X ^ 2) * (1 - X ^ (2 * n + 1))) =
      ((1 - X) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1)) * (1 + X) := by
    have hs : qPoch (X : PowerSeries ℚ) X (2 * n) * (1 - X ^ (2 * n + 1)) =
        qPoch X X (2 * n + 1) := by
      rw [qPoch_succ, ← pow_succ']
    calc
      (qPoch (X : PowerSeries ℚ) X (2 * n) * qPoch (-X) X (2 * n + 1)) *
          ((1 - X ^ 2) * (1 - X ^ (2 * n + 1)))
          = (qPoch (X : PowerSeries ℚ) X (2 * n) * (1 - X ^ (2 * n + 1))) *
              qPoch (-X) X (2 * n + 1) * ((1 - X) * (1 + X)) := by ring
      _ = (1 - X : PowerSeries ℚ) * (qPoch X X (2 * n + 1) * qPoch (-X) X (2 * n + 1)) *
            (1 + X) := by
            rw [hs]; ring
      _ = ((1 - X : PowerSeries ℚ) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1)) * (1 + X) := by
            rw [qPoch_X_mul_neg_X]
  rw [hrhs_eq] at hrel
  have hcancel :
      (qPoch (X : PowerSeries ℚ) X (2 * n) * qPoch (-X) X (2 * n + 1)) * beta' n = 1 + X := by
    have hinv := congrArg (fun z =>
      ((1 - X : PowerSeries ℚ) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ * z) hrel
    have hc : ((1 - X : PowerSeries ℚ) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ *
        ((1 - X : PowerSeries ℚ) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1)) = 1 := by
      rw [PowerSeries.inv_mul_cancel]
      simp [map_mul, hq2_2n1]
    calc
      (qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1)) * beta' n
          = 1 * ((qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1)) * beta' n) := by rw [one_mul]
      _ = ((1 - X) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ *
            ((1 - X) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1)) *
            ((qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1)) * beta' n) := by rw [hc]
      _ = ((1 - X) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ *
            ((qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1)) *
              ((1 - X) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1)) * beta' n) := by ring
      _ = ((1 - X) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1))⁻¹ *
            (((1 - X) * qPoch (X ^ 2) (X ^ 2) (2 * n + 1)) * (1 + X)) := by rw [hinv]
      _ = 1 * (1 + X) := by rw [← mul_assoc, hc]
      _ = 1 + X := one_mul _
  calc
    beta' n = 1 * beta' n := by rw [one_mul]
    _ = ((qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1))⁻¹ *
          (qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1))) * beta' n := by
          rw [PowerSeries.inv_mul_cancel _ hden]
    _ = (qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1))⁻¹ *
          ((qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1)) * beta' n) := by ring
    _ = (1 + X) * (qPoch X X (2 * n) * qPoch (-X) X (2 * n + 1))⁻¹ := by
          rw [hcancel, mul_comm]

private noncomputable def termR (r : ℕ) : PowerSeries ℚ :=
  let j := r / 3
  if r % 3 = 0 then
    X ^ (12 * j ^ 2 + 5 * j)
  else if r % 3 = 1 then
    X ^ (12 * j ^ 2 + 11 * j + 2) - X ^ (12 * j ^ 2 + 13 * j + 3)
  else
    -(X ^ (12 * j ^ 2 + 19 * j + 7))

private lemma mod_three_cases (r : ℕ) : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega

private lemma termR_eq (r : ℕ) :
    termR r = X ^ r * A_poly r * (1 - X ^ (2 * r + 1))⁻¹ := by
  have hne : constantCoeff (1 - X ^ (2 * r + 1) : PowerSeries ℚ) ≠ 0 := by
    rw [constantCoeff_one_sub (X_dvd_pow (by omega : 1 ≤ 2 * r + 1))]
    exact one_ne_zero
  have hm : termR r * (1 - X ^ (2 * r + 1)) = X ^ r * A_poly r := by
    rcases mod_three_cases r with hr | hr | hr
    · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
      have hd : (3 * j) / 3 = j := by omega
      simp only [termR, A_poly, hd, hr, ↓reduceIte]
      have hp1 : 2 * (3 * j) + 1 = 6 * j + 1 := by omega
      have hp2 : 3 * j + (12 * j ^ 2 + 2 * j) = 12 * j ^ 2 + 5 * j := by ring
      rw [hp1, ← hp2, pow_add]
      ring
    · have hdiv : r = 3 * (r / 3) + 1 := by omega
      set j := r / 3
      simp only [termR, A_poly, hr, Nat.one_ne_zero, ↓reduceIte]
      have h1 : ((X : PowerSeries ℚ) ^ (12 * j ^ 2 + 11 * j + 2) - X ^ (12 * j ^ 2 + 13 * j + 3)) *
          (1 - X ^ (2 * r + 1)) =
          X ^ (12 * j ^ 2 + 11 * j + 2) * (1 - X ^ (2 * j + 1)) * (1 - X ^ (6 * j + 3)) := by
        have hp1 : (12 * j ^ 2 + 11 * j + 2) + (2 * j + 1) = 12 * j ^ 2 + 13 * j + 3 := by ring
        have hp2 : 2 * r + 1 = 6 * j + 3 := by omega
        rw [hp2, ← hp1, pow_add]
        ring
      have hp3 : r + (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1) = 12 * (r / 3) ^ 2 + 11 * (r / 3) + 2 := by
        calc
          r + (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1)
              = (3 * (r / 3) + 1) + (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1) := by
                rw [show 3 * (r / 3) + 1 = r by omega]
          _ = 12 * (r / 3) ^ 2 + 11 * (r / 3) + 2 := by ring
      rw [h1]
      calc
        (X : PowerSeries ℚ) ^ (12 * j ^ 2 + 11 * j + 2) * (1 - X ^ (2 * j + 1)) *
            (1 - X ^ (6 * j + 3))
            = (X ^ r * X ^ (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1)) *
                (1 - X ^ (2 * (r / 3) + 1)) * (1 - X ^ (6 * (r / 3) + 3)) := by
              rw [← pow_add, hp3]
        _ = X ^ r * (X ^ (12 * (r / 3) ^ 2 + 8 * (r / 3) + 1) * (1 - X ^ (2 * (r / 3) + 1)) *
              (1 - X ^ (6 * (r / 3) + 3))) := by ring
    · have hdiv : r = 3 * (r / 3) + 2 := by omega
      set j := r / 3
      have hm1 : r % 3 ≠ 0 := by omega
      have hm2 : r % 3 ≠ 1 := by omega
      simp only [termR, A_poly, hm1, hm2, ↓reduceIte]
      have hp1 : 2 * r + 1 = 6 * (r / 3) + 5 := by omega
      have hp2 : r + (12 * (r / 3) ^ 2 + 16 * (r / 3) + 5) = 12 * (r / 3) ^ 2 + 19 * (r / 3) + 7 := by
        calc
          r + (12 * (r / 3) ^ 2 + 16 * (r / 3) + 5)
              = (3 * (r / 3) + 2) + (12 * (r / 3) ^ 2 + 16 * (r / 3) + 5) := by
                rw [show 3 * (r / 3) + 2 = r by omega]
          _ = 12 * (r / 3) ^ 2 + 19 * (r / 3) + 7 := by ring
      rw [hp1, mul_neg, ← mul_assoc, ← pow_add, hp2]
      ring
  calc
    termR r = termR r * ((1 - X ^ (2 * r + 1)) * (1 - X ^ (2 * r + 1))⁻¹) := by
          rw [PowerSeries.mul_inv_cancel _ hne, mul_one]
    _ = (termR r * (1 - X ^ (2 * r + 1))) * (1 - X ^ (2 * r + 1))⁻¹ := by ring
    _ = X ^ r * A_poly r * (1 - X ^ (2 * r + 1))⁻¹ := by rw [hm]

private lemma partialSum_mod (k : ℕ) :
    X ^ (k + 1) ∣ OMA.S_oeis_a268539.partialSum k - ∑ r ∈ Finset.range (k + 1), termR r := by
  have h1px_ne : constantCoeff (1 + X : PowerSeries ℚ) ≠ 0 := by
    rw [constantCoeff_one_add dvd_rfl]; exact one_ne_zero
  have h1mx_ne : constantCoeff (1 - X : PowerSeries ℚ) ≠ 0 := by
    rw [constantCoeff_one_sub dvd_rfl]; exact one_ne_zero
  have hlhs :
      (1 + X : PowerSeries ℚ) * OMA.S_oeis_a268539.partialSum k =
      ∑ n ∈ Finset.range (k + 1),
        qPoch (X ^ 2) (X ^ 2) n * qPoch X (X ^ 2) n * X ^ n * beta' n := by
    rw [OMA.S_oeis_a268539.partialSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← qPoch_neg_X_eq_prod_Icc, beta'_eq, PowerSeries.mul_inv_rev, ← qPoch_X_even_odd n]
    have hq2n : constantCoeff (qPoch (X : PowerSeries ℚ) X (2 * n)) ≠ 0 :=
      constantCoeff_qPoch_ne_zero dvd_rfl (2 * n)
    have hid : (1 + X : PowerSeries ℚ) * (X ^ n * (qPoch (-X) X (2 * n + 1))⁻¹) =
        (qPoch X X (2 * n) * (qPoch X X (2 * n))⁻¹) *
          ((1 + X) * (X ^ n * (qPoch (-X) X (2 * n + 1))⁻¹)) := by
      rw [PowerSeries.mul_inv_cancel _ hq2n, one_mul]
    rw [hid]
    ring
  have hswap :
      (∑ n ∈ Finset.range (k + 1),
        qPoch (X ^ 2) (X ^ 2) n * qPoch X (X ^ 2) n * X ^ n * beta' n) =
      ∑ r ∈ Finset.range (k + 1),
        alpha' r * ∑ n ∈ Finset.Ico r (k + 1),
          qPoch (X ^ 2) (X ^ 2) n * qPoch X (X ^ 2) n * X ^ n *
            (qPoch (X ^ 2) (X ^ 2) (n - r) * qPoch (X ^ 4) (X ^ 2) (n + r))⁻¹ := by
    simp only [beta', Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      omega
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      omega
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; ring
  have hmod :
      X ^ (k + 1) ∣
        (1 + X) * OMA.S_oeis_a268539.partialSum k -
        (1 + X) * ∑ r ∈ Finset.range (k + 1), termR r := by
    rw [hlhs, hswap, Finset.mul_sum]
    refine mod_sum (Finset.range (k + 1)) _ _ fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hin := mod_mul_left (alpha' r) (bailey_inner_sum_mod k r (by omega))
    have heq : alpha' r * ((1 - X ^ 2) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r) =
        (1 + X) * termR r := by
      rw [alpha', termR_eq]
      have h1mx_inv : (1 - X : PowerSeries ℚ)⁻¹ * (1 - X) = 1 :=
        PowerSeries.inv_mul_cancel _ h1mx_ne
      calc
        A_poly r * (1 - X)⁻¹ * ((1 - X ^ 2) * (1 - X ^ (2 * r + 1))⁻¹ * X ^ r)
            = ((1 - X)⁻¹ * (1 - X)) * (1 + X) * (X ^ r * A_poly r * (1 - X ^ (2 * r + 1))⁻¹) := by
              ring
        _ = (1 + X) * (X ^ r * A_poly r * (1 - X ^ (2 * r + 1))⁻¹) := by
              rw [h1mx_inv, one_mul]
    rwa [heq] at hin
  exact mod_cancel_unit h1px_ne hmod

end BridgeToPartialSum

section ArithmeticCharacterization

private lemma mod24_sq_mem {r : ℕ} (hr : r < 24) (hsq : r * r % 48 = 25) :
    r = 5 ∨ r = 11 ∨ r = 13 ∨ r = 19 := by
  decide +revert

private lemma termR_le_exponents (j : ℕ) :
    3 * j ≤ 12 * j ^ 2 + 5 * j ∧
    3 * j + 1 ≤ 12 * j ^ 2 + 11 * j + 2 ∧
    3 * j + 1 ≤ 12 * j ^ 2 + 13 * j + 3 ∧
    3 * j + 2 ≤ 12 * j ^ 2 + 19 * j + 7 := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private lemma sq_48_formulas (j : ℕ) :
    48 * (12 * j ^ 2 + 5 * j) + 25 = (24 * j + 5) ^ 2 ∧
    48 * (12 * j ^ 2 + 11 * j + 2) + 25 = (24 * j + 11) ^ 2 ∧
    48 * (12 * j ^ 2 + 13 * j + 3) + 25 = (24 * j + 13) ^ 2 ∧
    48 * (12 * j ^ 2 + 19 * j + 7) + 25 = (24 * j + 19) ^ 2 := by
  refine ⟨by ring, by ring, by ring, by ring⟩

private lemma coeff_termR (k r : ℕ) :
    coeff k (termR r) =
      let j := r / 3
      if r % 3 = 0 then (if k = 12 * j ^ 2 + 5 * j then (1 : ℚ) else 0)
      else if r % 3 = 1 then
        (if k = 12 * j ^ 2 + 11 * j + 2 then (1 : ℚ) else 0) -
        (if k = 12 * j ^ 2 + 13 * j + 3 then (1 : ℚ) else 0)
      else -(if k = 12 * j ^ 2 + 19 * j + 7 then (1 : ℚ) else 0) := by
  rcases mod_three_cases r with hr | hr | hr
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
    have hd : (3 * j) / 3 = j := by omega
    simp [termR, hd, hr]
  · simp [termR, hr]
  · have hm0 : r % 3 ≠ 0 := by omega
    have hm1 : r % 3 ≠ 1 := by omega
    simp [termR, hm0, hm1]

private lemma isSquare_iff_four_cases (k : ℕ) :
    OMA.S_oeis_a268539.P k ↔
      ∃ j : ℕ,
        k = 12 * j ^ 2 + 5 * j ∨
        k = 12 * j ^ 2 + 11 * j + 2 ∨
        k = 12 * j ^ 2 + 13 * j + 3 ∨
        k = 12 * j ^ 2 + 19 * j + 7 := by
  constructor
  · rintro ⟨h, hh⟩
    have h48 : (h % 24) * (h % 24) % 48 = 25 := by
      have hdiv := Nat.div_add_mod h 24
      set q := h / 24
      set r := h % 24
      have hsq : h * h = 48 * (12 * q ^ 2 + q * r) + r * r := by
        rw [← hdiv]
        ring
      have hmod : h * h % 48 = 25 := by
        rw [← hh]
        omega
      rw [hsq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hmod
      exact hmod
    have hr := mod24_sq_mem (Nat.mod_lt h (by omega)) h48
    refine ⟨h / 24, ?_⟩
    have hdiv := Nat.div_add_mod h 24
    set q := h / 24
    set r := h % 24
    rcases hr with hr5 | hr11 | hr13 | hr19
    · left
      have heq : 48 * k + 25 = 48 * (12 * q ^ 2 + 5 * q) + 25 := by
        rw [hh, ← hdiv, hr5]; ring
      omega
    · right; left
      have heq : 48 * k + 25 = 48 * (12 * q ^ 2 + 11 * q + 2) + 25 := by
        rw [hh, ← hdiv, hr11]; ring
      omega
    · right; right; left
      have heq : 48 * k + 25 = 48 * (12 * q ^ 2 + 13 * q + 3) + 25 := by
        rw [hh, ← hdiv, hr13]; ring
      omega
    · right; right; right
      have heq : 48 * k + 25 = 48 * (12 * q ^ 2 + 19 * q + 7) + 25 := by
        rw [hh, ← hdiv, hr19]; ring
      omega
  · rintro ⟨j, hk | hk | hk | hk⟩
    · refine ⟨24 * j + 5, ?_⟩
      rw [hk]
      have hsq := (sq_48_formulas j).1
      linarith [hsq]
    · refine ⟨24 * j + 11, ?_⟩
      rw [hk]
      have hsq := (sq_48_formulas j).2.1
      linarith [hsq]
    · refine ⟨24 * j + 13, ?_⟩
      rw [hk]
      have hsq := (sq_48_formulas j).2.2.1
      linarith [hsq]
    · refine ⟨24 * j + 19, ?_⟩
      rw [hk]
      have hsq := (sq_48_formulas j).2.2.2
      linarith [hsq]

private lemma unique_of_sq_48 {h₁ h₂ : ℕ} (h : h₁ ^ 2 = h₂ ^ 2) : h₁ = h₂ :=
  Nat.pow_left_injective (by omega) h

private lemma unique_j_rem {j₁ r₁ j₂ r₂ : ℕ} (hr1 : r₁ < 24) (hr2 : r₂ < 24)
    (h : 24 * j₁ + r₁ = 24 * j₂ + r₂) : j₁ = j₂ ∧ r₁ = r₂ := by
  omega

private lemma coeff_termR_sq_eq {k r : ℕ} (hne : coeff k (termR r) ≠ 0) :
    ∃ rem ∈ ({5, 11, 13, 19} : Finset ℕ),
      48 * k + 25 = (24 * (r / 3) + rem) ^ 2 ∧
      (r % 3 = 0 ↔ rem = 5) ∧
      (r % 3 = 1 ↔ rem = 11 ∨ rem = 13) ∧
      (r % 3 = 2 ↔ rem = 19) := by
  rw [coeff_termR] at hne
  set j := r / 3
  rcases mod_three_cases r with hr | hr | hr
  · simp only [hr, ↓reduceIte] at hne
    have hk : k = 12 * j ^ 2 + 5 * j := by
      by_contra hc; simp [hc] at hne
    refine ⟨5, by decide, ?_, by omega, by omega, by omega⟩
    rw [hk]; exact (sq_48_formulas j).1
  · simp only [hr, ↓reduceIte] at hne
    by_cases h1 : k = 12 * j ^ 2 + 11 * j + 2
    · refine ⟨11, by decide, ?_, by omega, by omega, by omega⟩
      rw [h1]; exact (sq_48_formulas j).2.1
    · have h2 : k = 12 * j ^ 2 + 13 * j + 3 := by
        by_contra hc; simp [h1, hc] at hne
      refine ⟨13, by decide, ?_, by omega, by omega, by omega⟩
      rw [h2]; exact (sq_48_formulas j).2.2.1
  · have hm0 : r % 3 ≠ 0 := by omega
    have hm1 : r % 3 ≠ 1 := by omega
    simp only [hm0, hm1, ↓reduceIte] at hne
    have hk : k = 12 * j ^ 2 + 19 * j + 7 := by
      by_contra hc; simp [hc] at hne
    refine ⟨19, by decide, ?_, by omega, by omega, by omega⟩
    rw [hk]; exact (sq_48_formulas j).2.2.2

private lemma exists_unique_termR_of_isSquare {k : ℕ} (hp : OMA.S_oeis_a268539.P k) :
    ∃ r₀ ∈ Finset.range (k + 1),
      coeff k (termR r₀) ≠ 0 ∧ ∀ r, coeff k (termR r) ≠ 0 → r = r₀ := by
  rw [isSquare_iff_four_cases] at hp
  rcases hp with ⟨j, hk | hk | hk | hk⟩
  · refine ⟨3 * j, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; have := (termR_le_exponents j).1; omega
    · rw [coeff_termR, Nat.mul_div_right _ (by omega : 0 < 3), Nat.mul_mod_right]
      simp [hk]
    · intro r hr
      rcases coeff_termR_sq_eq hr with ⟨rem, hmem, hsq, hm0, _, _⟩
      have hrem24 : rem < 24 := by fin_cases hmem <;> omega
      have hsq2 : (24 * j + 5) ^ 2 = (24 * (r / 3) + rem) ^ 2 := by
        rw [← (sq_48_formulas j).1, ← hk, hsq]
      obtain ⟨hj, hrem⟩ := unique_j_rem (by omega) hrem24 (unique_of_sq_48 hsq2)
      have hmod : r % 3 = 0 := hm0.mpr hrem.symm
      omega
  · refine ⟨3 * j + 1, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; have := (termR_le_exponents j).2.1; omega
    · rw [coeff_termR, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]
      dsimp only
      rw [if_neg (by omega : ¬(1 = 0)), if_pos rfl, if_pos hk,
        if_neg (by omega : k ≠ 12 * j ^ 2 + 13 * j + 3)]
      norm_num
    · intro r hr
      rcases coeff_termR_sq_eq hr with ⟨rem, hmem, hsq, _, hm1, _⟩
      have hrem24 : rem < 24 := by fin_cases hmem <;> omega
      have hsq2 : (24 * j + 11) ^ 2 = (24 * (r / 3) + rem) ^ 2 := by
        rw [← (sq_48_formulas j).2.1, ← hk, hsq]
      obtain ⟨hj, hrem⟩ := unique_j_rem (by omega) hrem24 (unique_of_sq_48 hsq2)
      have hmod : r % 3 = 1 := hm1.mpr (Or.inl hrem.symm)
      omega
  · refine ⟨3 * j + 1, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; have := (termR_le_exponents j).2.2.1; omega
    · rw [coeff_termR, show (3 * j + 1) / 3 = j by omega, show (3 * j + 1) % 3 = 1 by omega]
      dsimp only
      rw [if_neg (by omega : ¬(1 = 0)), if_pos rfl,
        if_neg (by omega : k ≠ 12 * j ^ 2 + 11 * j + 2), if_pos hk]
      norm_num
    · intro r hr
      rcases coeff_termR_sq_eq hr with ⟨rem, hmem, hsq, _, hm1, _⟩
      have hrem24 : rem < 24 := by fin_cases hmem <;> omega
      have hsq2 : (24 * j + 13) ^ 2 = (24 * (r / 3) + rem) ^ 2 := by
        rw [← (sq_48_formulas j).2.2.1, ← hk, hsq]
      obtain ⟨hj, hrem⟩ := unique_j_rem (by omega) hrem24 (unique_of_sq_48 hsq2)
      have hmod : r % 3 = 1 := hm1.mpr (Or.inr hrem.symm)
      omega
  · refine ⟨3 * j + 2, ?_, ?_, ?_⟩
    · rw [Finset.mem_range]; have := (termR_le_exponents j).2.2.2; omega
    · rw [coeff_termR, show (3 * j + 2) / 3 = j by omega, show (3 * j + 2) % 3 = 2 by omega]
      simp [hk]
    · intro r hr
      rcases coeff_termR_sq_eq hr with ⟨rem, hmem, hsq, _, _, hm2⟩
      have hrem24 : rem < 24 := by fin_cases hmem <;> omega
      have hsq2 : (24 * j + 19) ^ 2 = (24 * (r / 3) + rem) ^ 2 := by
        rw [← (sq_48_formulas j).2.2.2, ← hk, hsq]
      obtain ⟨hj, hrem⟩ := unique_j_rem (by omega) hrem24 (unique_of_sq_48 hsq2)
      have hmod : r % 3 = 2 := hm2.mpr hrem.symm
      omega

end ArithmeticCharacterization

end OMA.S_oeis_a268539_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a268539.main := by
  intro k
  open OMA.S_oeis_a268539_Proof in
  have hck : OMA.S_oeis_a268539.c k =
      ∑ r ∈ Finset.range (k + 1), PowerSeries.coeff k (termR r) := by
    rw [OMA.S_oeis_a268539.c, coeff_eq_of_mod (partialSum_mod k), map_sum]
  rw [hck]
  constructor
  · intro hne
    by_contra hnp
    apply hne
    refine Finset.sum_eq_zero fun r _ => ?_
    by_contra hcr
    rcases coeff_termR_sq_eq hcr with ⟨rem, hmem, hsq, _⟩
    apply hnp
    exact ⟨24 * (r / 3) + rem, by rw [hsq, sq]⟩
  · intro hp
    rcases exists_unique_termR_of_isSquare hp with ⟨r₀, hmem, hne, huniq⟩
    rw [Finset.sum_eq_single r₀ (fun r _ hr => by by_contra hcr; exact hr (huniq r hcr))
      (fun h => absurd hmem h)]
    exact hne

