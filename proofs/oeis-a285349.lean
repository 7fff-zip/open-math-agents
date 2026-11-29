import OMAStatements.S_oeis_a285349

namespace OMA.P_oeis_a285349

open OMA.S_oeis_a285349

-- Part 1: Truncated PowerSeries agreement utilities and basic product/series helpers

private def AgreeUpTo {R : Type*} [Semiring R] (N : ℕ) (F G : PowerSeries R) : Prop :=
  ∀ k ≤ N, PowerSeries.coeff k F = PowerSeries.coeff k G

private lemma agree_refl {R : Type*} [Semiring R] {N : ℕ} (F : PowerSeries R) : AgreeUpTo N F F :=
  fun _ _ => rfl

private lemma agree_symm {R : Type*} [Semiring R] {N : ℕ} {F G : PowerSeries R} (h : AgreeUpTo N F G) :
    AgreeUpTo N G F :=
  fun k hk => (h k hk).symm

private lemma agree_trans {R : Type*} [Semiring R] {N : ℕ} {F G H : PowerSeries R}
    (h1 : AgreeUpTo N F G) (h2 : AgreeUpTo N G H) : AgreeUpTo N F H :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma agree_mono {R : Type*} [Semiring R] {M N : ℕ} (hMN : M ≤ N) {F G : PowerSeries R}
    (h : AgreeUpTo N F G) : AgreeUpTo M F G :=
  fun k hk => h k (hk.trans hMN)

private lemma agree_add {R : Type*} [Semiring R] {N : ℕ} {F1 F2 G1 G2 : PowerSeries R}
    (h1 : AgreeUpTo N F1 G1) (h2 : AgreeUpTo N F2 G2) : AgreeUpTo N (F1 + F2) (G1 + G2) := by
  intro k hk
  rw [map_add, map_add, h1 k hk, h2 k hk]

private lemma agree_sub {R : Type*} [Ring R] {N : ℕ} {F1 F2 G1 G2 : PowerSeries R}
    (h1 : AgreeUpTo N F1 G1) (h2 : AgreeUpTo N F2 G2) : AgreeUpTo N (F1 - F2) (G1 - G2) := by
  intro k hk
  rw [map_sub, map_sub, h1 k hk, h2 k hk]

private lemma agree_neg {R : Type*} [Ring R] {N : ℕ} {F G : PowerSeries R}
    (h : AgreeUpTo N F G) : AgreeUpTo N (-F) (-G) := by
  intro k hk
  rw [map_neg, map_neg, h k hk]

private lemma agree_mul_left {R : Type*} [Semiring R] {N : ℕ} (H : PowerSeries R)
    {F G : PowerSeries R} (h : AgreeUpTo N F G) : AgreeUpTo N (H * F) (H * G) := by
  intro k hk
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a H * PowerSeries.coeff b F),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a H * PowerSeries.coeff b G)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (k - i) (by omega)]

private lemma agree_mul_right {R : Type*} [CommSemiring R] {N : ℕ} (H : PowerSeries R)
    {F G : PowerSeries R} (h : AgreeUpTo N F G) : AgreeUpTo N (F * H) (G * H) := by
  rw [mul_comm F H, mul_comm G H]
  exact agree_mul_left H h

private lemma agree_mul {R : Type*} [CommSemiring R] {N : ℕ} {F1 F2 G1 G2 : PowerSeries R}
    (h1 : AgreeUpTo N F1 G1) (h2 : AgreeUpTo N F2 G2) : AgreeUpTo N (F1 * F2) (G1 * G2) :=
  agree_trans (agree_mul_right F2 h1) (agree_mul_left G1 h2)

private lemma agree_pow {R : Type*} [CommSemiring R] {N : ℕ} (m : ℕ) {F G : PowerSeries R}
    (h : AgreeUpTo N F G) : AgreeUpTo N (F ^ m) (G ^ m) := by
  induction m with
  | zero => simp [agree_refl]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact agree_mul ih h

private lemma agree_X_pow_mul_cancel {R : Type*} [Semiring R] {N d : ℕ} {F G : PowerSeries R}
    (h : AgreeUpTo (N + d) ((PowerSeries.X : PowerSeries R) ^ d * F)
      ((PowerSeries.X : PowerSeries R) ^ d * G)) :
    AgreeUpTo N F G := by
  intro k hk
  have h1 := h (d + k) (by omega)
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul'] at h1
  simpa using h1

private lemma agree_cancel_unit {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {N : ℕ} {U F G : PowerSeries R} (hU : PowerSeries.coeff 0 U ≠ 0)
    (h : AgreeUpTo N (U * F) (U * G)) : AgreeUpTo N F G := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hcoeff := h k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a U * PowerSeries.coeff b F),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff a U * PowerSeries.coeff b G),
      Finset.sum_range_succ', Finset.sum_range_succ'] at hcoeff
    have hprev :
        ∑ x ∈ Finset.range k, PowerSeries.coeff (x + 1) U * PowerSeries.coeff (k - (x + 1)) F =
        ∑ x ∈ Finset.range k, PowerSeries.coeff (x + 1) U * PowerSeries.coeff (k - (x + 1)) G := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := Finset.mem_range.mp hx
      rw [ih (k - (x + 1)) (by omega) (by omega)]
    simp only [Nat.sub_zero] at hcoeff
    rw [hprev] at hcoeff
    have hmul : PowerSeries.coeff 0 U * PowerSeries.coeff k F =
        PowerSeries.coeff 0 U * PowerSeries.coeff k G := add_left_cancel hcoeff
    exact mul_left_cancel₀ hU hmul

private lemma agree_cube_root {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {N : ℕ} {P Q : PowerSeries R}
    (hP0 : PowerSeries.coeff 0 P = 1) (hQ0 : PowerSeries.coeff 0 Q = 1)
    (h : AgreeUpTo N (P ^ 3) (Q ^ 3)) : AgreeUpTo N P Q := by
  set S : PowerSeries R := P ^ 2 + P * Q + Q ^ 2
  have hS0 : PowerSeries.coeff 0 S = 3 := by
    dsimp only [S]
    simp only [map_add, sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, hP0, hQ0]
    norm_num
  have hS0_ne : PowerSeries.coeff 0 S ≠ 0 := by
    rw [hS0]
    exact OfNat.ofNat_ne_zero 3
  have hid : S * P = S * Q + (P ^ 3 - Q ^ 3) := by
    dsimp only [S]; ring
  have hzero : AgreeUpTo N (P ^ 3 - Q ^ 3) 0 := by
    intro k hk
    rw [map_sub, map_zero, h k hk, sub_self]
  have hSP : AgreeUpTo N (S * P) (S * Q) := by
    rw [hid]
    have := agree_add (agree_refl (S * Q)) hzero
    simpa using this
  exact agree_cancel_unit hS0_ne hSP

private lemma agree_one_sub_C_X_pow {R : Type*} [Ring R] {N d : ℕ} (c : R) (hd : N < d) :
    AgreeUpTo N (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries R) ^ d) 1 := by
  intro k hk
  rw [map_sub, PowerSeries.coeff_one]
  have hne : k ≠ d := by omega
  have hc : PowerSeries.coeff k (PowerSeries.C c * (PowerSeries.X : PowerSeries R) ^ d) = 0 := by
    rw [PowerSeries.coeff_C_mul_X_pow, if_neg hne]
  rw [hc, sub_zero]

private lemma agree_one_sub_X_pow {R : Type*} [Ring R] {N d : ℕ} (hd : N < d) :
    AgreeUpTo N (1 - (PowerSeries.X : PowerSeries R) ^ d) 1 := by
  simpa using agree_one_sub_C_X_pow (1 : R) hd

private lemma agree_prod_one_sub_high {R : Type*} [CommRing R] {ι : Type*} {N : ℕ}
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, N < f i) :
    AgreeUpTo N (∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries R) ^ f i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agree_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := agree_one_sub_X_pow (R := R) (hf a (Finset.mem_insert_self a s))
    have hs' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa using agree_mul ha' hs'

private lemma agree_prod_one_sub_mono {R : Type*} [CommRing R] {ι : Type*} {N : ℕ}
    {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℕ)
    (ht : ∀ i ∈ t, i ∉ s → N < f i) :
    AgreeUpTo N (∏ i ∈ t, (1 - (PowerSeries.X : PowerSeries R) ^ f i))
      (∏ i ∈ s, (1 - (PowerSeries.X : PowerSeries R) ^ f i)) := by
  classical
  have hdisj : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hunion : s ∪ (t \ s) = t := Finset.union_sdiff_of_subset hst
  rw [← hunion, Finset.prod_union hdisj]
  have hhi := agree_prod_one_sub_high (R := R) (t \ s) f fun i hi =>
    ht i (Finset.mem_sdiff.mp hi).1 (Finset.mem_sdiff.mp hi).2
  simpa using agree_mul (agree_refl _) hhi

private lemma coeff_zero_mul' {R : Type*} [Semiring R] (F G : PowerSeries R) :
    PowerSeries.coeff 0 (F * G) = PowerSeries.coeff 0 F * PowerSeries.coeff 0 G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma coeff_zero_one_sub_C_X_pow {R : Type*} [Ring R] (c : R) {d : ℕ} (hd : 0 < d) :
    PowerSeries.coeff 0 (1 - PowerSeries.C c * (PowerSeries.X : PowerSeries R) ^ d) = 1 := by
  rw [map_sub, PowerSeries.coeff_one, if_pos rfl, PowerSeries.coeff_C_mul_X_pow,
    if_neg (by omega), sub_zero]

private lemma coeff_zero_prod {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (g : ι → PowerSeries R) (hg : ∀ i ∈ s, PowerSeries.coeff 0 (g i) = 1) :
    PowerSeries.coeff 0 (∏ i ∈ s, g i) = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_zero_mul',
      hg a (Finset.mem_insert_self a s), ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)),
      mul_one]

-- Geo and cast utilities for PowerSeries ℤ -> PowerSeries ℚ

private noncomputable def i2q : PowerSeries ℤ →+* PowerSeries ℚ :=
  PowerSeries.map (Int.castRingHom ℚ)

private lemma i2q_X : i2q (PowerSeries.X : PowerSeries ℤ) = (PowerSeries.X : PowerSeries ℚ) := by
  simp [i2q]

private lemma i2q_coeff (k : ℕ) (F : PowerSeries ℤ) :
    PowerSeries.coeff k (i2q F) = ((PowerSeries.coeff (R := ℤ) k F : ℤ) : ℚ) := by
  rw [i2q, PowerSeries.coeff_map]
  rfl

private lemma geo_mul_one_sub {m : ℕ} (hm : 0 < m) :
    geo m * (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) = 1 := by
  ext k
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one]
  have hmul : PowerSeries.coeff k (geo m * (PowerSeries.X : PowerSeries ℤ) ^ m) =
      if m ≤ k then PowerSeries.coeff (k - m) (geo m) else 0 := by
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
  rw [hmul]
  simp only [geo, PowerSeries.coeff_mk]
  by_cases h0 : k = 0
  · subst h0
    have hnot : ¬ m ≤ 0 := by omega
    simp [hnot]
  · rw [if_neg h0]
    by_cases hle : m ≤ k
    · have hdvd : m ∣ k - m ↔ m ∣ k := ⟨fun h => by
          have : k = (k - m) + m := by omega
          rw [this]; exact dvd_add h (dvd_refl m),
        fun h => Nat.dvd_sub h (dvd_refl m)⟩
      rw [if_pos hle]
      by_cases hk : m ∣ k
      · have hk' : m ∣ k - m := hdvd.mpr hk
        simp [hk, hk']
      · have hk' : ¬ m ∣ k - m := fun h => hk (hdvd.mp h)
        simp [hk, hk']
    · have hndvd : ¬ m ∣ k := fun h => by
        have := Nat.le_of_dvd (by omega) h
        omega
      rw [if_neg hle, if_neg hndvd]
      ring

private lemma R_mul_Rinv {s : ℕ} (hs : 0 < s) (N : ℕ) : R s N * Rinv s N = 1 := by
  unfold R Rinv
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun n _ => ?_
  have h2 : geo (s * (5 * n + 2)) * (1 - PowerSeries.X ^ (s * (5 * n + 2))) = 1 :=
    geo_mul_one_sub (by positivity)
  have h3 : geo (s * (5 * n + 3)) * (1 - PowerSeries.X ^ (s * (5 * n + 3))) = 1 :=
    geo_mul_one_sub (by positivity)
  have h1 : geo (s * (5 * n + 1)) * (1 - PowerSeries.X ^ (s * (5 * n + 1))) = 1 :=
    geo_mul_one_sub (by positivity)
  have h4 : geo (s * (5 * n + 4)) * (1 - PowerSeries.X ^ (s * (5 * n + 4))) = 1 :=
    geo_mul_one_sub (by positivity)
  calc ((1 - PowerSeries.X ^ (s * (5 * n + 4))) * (1 - PowerSeries.X ^ (s * (5 * n + 1))) *
          geo (s * (5 * n + 3)) * geo (s * (5 * n + 2))) *
        (geo (s * (5 * n + 4)) * geo (s * (5 * n + 1)) *
          (1 - PowerSeries.X ^ (s * (5 * n + 3))) * (1 - PowerSeries.X ^ (s * (5 * n + 2))))
      = (geo (s * (5 * n + 4)) * (1 - PowerSeries.X ^ (s * (5 * n + 4)))) *
        (geo (s * (5 * n + 1)) * (1 - PowerSeries.X ^ (s * (5 * n + 1)))) *
        (geo (s * (5 * n + 3)) * (1 - PowerSeries.X ^ (s * (5 * n + 3)))) *
        (geo (s * (5 * n + 2)) * (1 - PowerSeries.X ^ (s * (5 * n + 2)))) := by ring
    _ = 1 := by rw [h4, h1, h3, h2]; ring

-- Finite product definitions in PowerSeries ℚ

private noncomputable def fProd (s M : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.Icc 1 M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * m))

private noncomputable def Aprod (s M : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.range M,
    ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 1))) *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 4))))

private noncomputable def Bprod (s M : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.range M,
    ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 2))) *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 3))))

private lemma coeff_zero_fProd (s M : ℕ) (hs : 0 < s) :
    PowerSeries.coeff 0 (fProd s M) = 1 :=
  coeff_zero_prod _ _ fun m hm => by
    have hm1 := (Finset.mem_Icc.mp hm).1
    rw [show (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * m)) =
      1 - PowerSeries.C (1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (s * m) by simp]
    exact coeff_zero_one_sub_C_X_pow (1 : ℚ) (by positivity)

private lemma coeff_zero_Aprod (s M : ℕ) (hs : 0 < s) :
    PowerSeries.coeff 0 (Aprod s M) = 1 := by
  refine coeff_zero_prod _ _ fun m _ => ?_
  rw [coeff_zero_mul',
    show (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 1))) =
      1 - PowerSeries.C (1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 1)) by simp,
    show (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 4))) =
      1 - PowerSeries.C (1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 4)) by simp,
    coeff_zero_one_sub_C_X_pow (1 : ℚ) (by positivity),
    coeff_zero_one_sub_C_X_pow (1 : ℚ) (by positivity), mul_one]

private lemma coeff_zero_Bprod (s M : ℕ) (hs : 0 < s) :
    PowerSeries.coeff 0 (Bprod s M) = 1 := by
  refine coeff_zero_prod _ _ fun m _ => ?_
  rw [coeff_zero_mul',
    show (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 2))) =
      1 - PowerSeries.C (1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 2)) by simp,
    show (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 3))) =
      1 - PowerSeries.C (1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 3)) by simp,
    coeff_zero_one_sub_C_X_pow (1 : ℚ) (by positivity),
    coeff_zero_one_sub_C_X_pow (1 : ℚ) (by positivity), mul_one]

private lemma coeff_zero_phiNeg (s M : ℕ) (hs : 0 < s) :
    PowerSeries.coeff 0 (i2q (phiNeg s M)) = 1 := by
  rw [i2q_coeff]
  suffices h : PowerSeries.coeff 0 (phiNeg s M) = 1 by rw [h]; norm_num
  unfold phiNeg
  rw [map_add, PowerSeries.coeff_one, if_pos rfl,
    show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_sum]
  have hsum : ∑ k ∈ Finset.Icc 1 M,
      PowerSeries.coeff 0 ((-1 : PowerSeries ℤ) ^ k * PowerSeries.X ^ (s * k ^ 2)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hexp : 0 < s * k ^ 2 := by positivity
    rw [mul_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [hsum, mul_zero, add_zero]

private lemma i2q_R_mul_Bprod {s M : ℕ} (hs : 0 < s) :
    i2q (R s M) * Bprod s M = Aprod s M := by
  unfold R Bprod Aprod
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  have h2 : i2q (geo (s * (5 * n + 2))) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * n + 2))) = 1 := by
    have := congrArg i2q (geo_mul_one_sub (m := s * (5 * n + 2)) (by positivity))
    simpa [i2q] using this
  have h3 : i2q (geo (s * (5 * n + 3))) * (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * n + 3))) = 1 := by
    have := congrArg i2q (geo_mul_one_sub (m := s * (5 * n + 3)) (by positivity))
    simpa [i2q] using this
  simp only [map_mul, map_sub, map_one, map_pow, i2q_X]
  calc (1 - PowerSeries.X ^ (s * (5 * n + 4))) * (1 - PowerSeries.X ^ (s * (5 * n + 1))) *
        i2q (geo (s * (5 * n + 3))) * i2q (geo (s * (5 * n + 2))) *
        ((1 - PowerSeries.X ^ (s * (5 * n + 2))) * (1 - PowerSeries.X ^ (s * (5 * n + 3))))
      = (1 - PowerSeries.X ^ (s * (5 * n + 1))) * (1 - PowerSeries.X ^ (s * (5 * n + 4))) *
        (i2q (geo (s * (5 * n + 2))) * (1 - PowerSeries.X ^ (s * (5 * n + 2)))) *
        (i2q (geo (s * (5 * n + 3))) * (1 - PowerSeries.X ^ (s * (5 * n + 3)))) := by ring
    _ = (1 - PowerSeries.X ^ (s * (5 * n + 1))) * (1 - PowerSeries.X ^ (s * (5 * n + 4))) := by
        rw [h2, h3]; ring

private lemma Aprod_mul_Bprod_mul_fProd (s M : ℕ) :
    Aprod s M * Bprod s M * fProd (5 * s) M = fProd s (5 * M) := by
  unfold Aprod Bprod fProd
  have h5 : ∏ m ∈ Finset.Icc 1 M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (5 * s * m)) =
      ∏ m ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 5))) := by
    refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Icc] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm; exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      have hexp : 5 * s * m = s * (5 * (m - 1) + 5) := by
        calc 5 * s * m = s * (5 * m) := by ring
          _ = s * (5 * (m - 1) + 5) := by congr 1; omega
      rw [hexp]
  rw [h5, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hpart : (∏ m ∈ Finset.range M,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 4))) *
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 2))) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 3)))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + 5))))) =
      ∏ m ∈ Finset.range M, ∏ j ∈ Finset.Icc 1 5,
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * m + j))) := by
    refine Finset.prod_congr rfl fun m _ => ?_
    have hIcc : Finset.Icc 1 5 = ({1, 2, 3, 4, 5} : Finset ℕ) := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  rw [hpart, ← Finset.prod_product']
  refine Finset.prod_bij (fun p _ => 5 * p.1 + p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp1 hp2
    ext <;> omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    refine ⟨((x - 1) / 5, (x - 1) % 5 + 1), ?_, by omega⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  · intro p _; rfl

private lemma agree_R_mono {s M1 M2 N : ℕ} (hs : 0 < s) (hM1 : N + 1 ≤ M1) (hM2 : M1 ≤ M2) :
    AgreeUpTo N (R s M1) (R s M2) := by
  have hsplit : Finset.range M2 = Finset.range M1 ∪ Finset.Ico M1 M2 := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range M1) (Finset.Ico M1 M2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  unfold R
  rw [hsplit, Finset.prod_union hdisj]
  have hhi : AgreeUpTo N (∏ n ∈ Finset.Ico M1 M2,
      ((1 - PowerSeries.X ^ (s * (5 * n + 4))) * (1 - PowerSeries.X ^ (s * (5 * n + 1))) *
        geo (s * (5 * n + 3)) * geo (s * (5 * n + 2)))) 1 := by
    have hfactor : ∀ n ∈ Finset.Ico M1 M2,
        AgreeUpTo N ((1 - PowerSeries.X ^ (s * (5 * n + 4))) * (1 - PowerSeries.X ^ (s * (5 * n + 1))) *
          geo (s * (5 * n + 3)) * geo (s * (5 * n + 2))) 1 := by
      intro n hn
      have hn1 : M1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hgeo : ∀ m : ℕ, N < m → AgreeUpTo N (geo m) 1 := by
        intro m hm k hk
        rw [PowerSeries.coeff_one]
        simp only [geo, PowerSeries.coeff_mk]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hdvd : m ∣ k
          · exfalso; have := Nat.le_of_dvd (by omega) hdvd; omega
          · simp [hk0, hdvd]
      have a4 := agree_one_sub_X_pow (R := ℤ) (N := N) (d := s * (5 * n + 4)) (by nlinarith)
      have a1 := agree_one_sub_X_pow (R := ℤ) (N := N) (d := s * (5 * n + 1)) (by nlinarith)
      have a3 := hgeo (s * (5 * n + 3)) (by nlinarith)
      have a2 := hgeo (s * (5 * n + 2)) (by nlinarith)
      simpa using agree_mul (agree_mul (agree_mul a4 a1) a3) a2
    generalize ht : Finset.Ico M1 M2 = t at hfactor ⊢
    clear hsplit hdisj ht
    induction t using Finset.induction_on with
    | empty => simp [agree_refl]
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]
      have ha' := hfactor a (Finset.mem_insert_self a u)
      have hs' := ih fun i hi => hfactor i (Finset.mem_insert_of_mem hi)
      simpa using agree_mul ha' hs'
  simpa using agree_symm (agree_mul (agree_refl _) hhi)

private lemma agree_Rinv_mono {s M1 M2 N : ℕ} (hs : 0 < s) (hM1 : N + 1 ≤ M1) (hM2 : M1 ≤ M2) :
    AgreeUpTo N (Rinv s M1) (Rinv s M2) := by
  have hsplit : Finset.range M2 = Finset.range M1 ∪ Finset.Ico M1 M2 := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range M1) (Finset.Ico M1 M2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  unfold Rinv
  rw [hsplit, Finset.prod_union hdisj]
  have hhi : AgreeUpTo N (∏ n ∈ Finset.Ico M1 M2,
      (geo (s * (5 * n + 4)) * geo (s * (5 * n + 1)) *
        (1 - PowerSeries.X ^ (s * (5 * n + 3))) * (1 - PowerSeries.X ^ (s * (5 * n + 2))))) 1 := by
    have hfactor : ∀ n ∈ Finset.Ico M1 M2,
        AgreeUpTo N (geo (s * (5 * n + 4)) * geo (s * (5 * n + 1)) *
          (1 - PowerSeries.X ^ (s * (5 * n + 3))) * (1 - PowerSeries.X ^ (s * (5 * n + 2)))) 1 := by
      intro n hn
      have hn1 : M1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hgeo : ∀ m : ℕ, N < m → AgreeUpTo N (geo m) 1 := by
        intro m hm k hk
        rw [PowerSeries.coeff_one]
        simp only [geo, PowerSeries.coeff_mk]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · by_cases hdvd : m ∣ k
          · exfalso; have := Nat.le_of_dvd (by omega) hdvd; omega
          · simp [hk0, hdvd]
      have a4 := hgeo (s * (5 * n + 4)) (by nlinarith)
      have a1 := hgeo (s * (5 * n + 1)) (by nlinarith)
      have a3 := agree_one_sub_X_pow (R := ℤ) (N := N) (d := s * (5 * n + 3)) (by nlinarith)
      have a2 := agree_one_sub_X_pow (R := ℤ) (N := N) (d := s * (5 * n + 2)) (by nlinarith)
      simpa using agree_mul (agree_mul (agree_mul a4 a1) a3) a2
    generalize ht : Finset.Ico M1 M2 = t at hfactor ⊢
    clear hsplit hdisj ht
    induction t using Finset.induction_on with
    | empty => simp [agree_refl]
    | insert a u ha ih =>
      rw [Finset.prod_insert ha]
      have ha' := hfactor a (Finset.mem_insert_self a u)
      have hs' := ih fun i hi => hfactor i (Finset.mem_insert_of_mem hi)
      simpa using agree_mul ha' hs'
  simpa using agree_symm (agree_mul (agree_refl _) hhi)

private lemma agree_phiNeg_mono {s M1 M2 N : ℕ} (hs : 0 < s) (hM1 : N + 1 ≤ M1) (hM2 : M1 ≤ M2) :
    AgreeUpTo N (phiNeg s M1) (phiNeg s M2) := by
  have hsplit : Finset.Icc 1 M2 = Finset.Icc 1 M1 ∪ Finset.Icc (M1 + 1) M2 := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M1) (Finset.Icc (M1 + 1) M2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  unfold phiNeg
  intro k hk
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hhi : PowerSeries.coeff k (2 * ∑ x ∈ Finset.Icc (M1 + 1) M2,
      (-1 : PowerSeries ℤ) ^ x * PowerSeries.X ^ (s * x ^ 2)) = 0 := by
    rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_sum]
    have hz : ∑ x ∈ Finset.Icc (M1 + 1) M2,
        PowerSeries.coeff k ((-1 : PowerSeries ℤ) ^ x * PowerSeries.X ^ (s * x ^ 2)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx1 : M1 + 1 ≤ x := (Finset.mem_Icc.mp hx).1
      have hxsq : k < s * x ^ 2 := by nlinarith
      rw [mul_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    rw [hz, mul_zero]
  simp only [map_add, hhi, add_zero]

private lemma agree_i2q {N : ℕ} {F G : PowerSeries ℤ} (h : AgreeUpTo N F G) :
    AgreeUpTo N (i2q F) (i2q G) := by
  intro k hk
  rw [i2q_coeff, i2q_coeff, h k hk]

-- Part 2: Finite polynomial Jacobi Triple Product and specializations

private abbrev QPoly := Polynomial ℤ
private noncomputable abbrev qVar : QPoly := Polynomial.X
private noncomputable abbrev ZVar : Polynomial QPoly := Polynomial.X

private noncomputable def Qprod (n : ℕ) : QPoly :=
  ∏ i ∈ Finset.Icc 1 n, (1 - qVar ^ (2 * i))

private noncomputable def PmatA (M : ℕ) : Polynomial QPoly :=
  ∏ m ∈ Finset.Icc 1 M, (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))

private noncomputable def PmatB (M : ℕ) : Polynomial QPoly :=
  ∏ m ∈ Finset.Icc 1 M, (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar)

private noncomputable def Pmat (M : ℕ) : Polynomial QPoly := PmatA M * PmatB M

private lemma one_sub_qVar_pow_ne_zero {d : ℕ} (hd : 0 < d) : (1 - qVar ^ d : QPoly) ≠ 0 := by
  intro h
  have h0 := congrArg (fun p : QPoly => p.coeff 0) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one_zero, qVar, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at h0
  have hne : (0 : ℕ) ≠ d := by omega
  simp [hne] at h0

private lemma Qprod_ne_zero (n : ℕ) : Qprod n ≠ 0 := by
  unfold Qprod
  rw [Finset.prod_ne_zero_iff]
  intro i hi
  have hi1 := (Finset.mem_Icc.mp hi).1
  exact one_sub_qVar_pow_ne_zero (by omega)

private lemma Qprod_succ (n : ℕ) : Qprod (n + 1) = Qprod n * (1 - qVar ^ (2 * (n + 1))) := by
  unfold Qprod
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hset, Finset.prod_insert (by simp), mul_comm]

private lemma Qprod_split {a b : ℕ} (hab : a ≤ b) :
    Qprod b = Qprod a * ∏ i ∈ Finset.Icc (a + 1) b, (1 - qVar ^ (2 * i)) := by
  unfold Qprod
  have hdisj : Disjoint (Finset.Icc 1 a) (Finset.Icc (a + 1) b) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hunion : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Icc (a + 1) b := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [hunion, Finset.prod_union hdisj]

private lemma coeff_comp_C_mul_X (f : Polynomial QPoly) (c : QPoly) (j : ℕ) :
    (f.comp (Polynomial.C c * ZVar)).coeff j = c ^ j * f.coeff j := by
  induction f using Polynomial.induction_on' generalizing j with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← Polynomial.C_mul,
      show ZVar ^ n = Polynomial.X ^ n from rfl, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_monomial]
    by_cases h : j = n
    · subst h; simp; ring
    · have h' : n ≠ j := Ne.symm h
      simp [h, h']

private lemma PmatA_func_eq {M : ℕ} (hM : 1 ≤ M) :
    (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) * (PmatA M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C qVar * ZVar) * PmatA M := by
  have hcomp : (PmatA M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      ∏ m ∈ Finset.Icc 1 M, (Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * m - 1))) := by
    unfold PmatA
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [ZVar]
  rw [hcomp]
  have hsplit1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplitM : Finset.Icc 1 M = insert M (Finset.Icc 1 (M - 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit1, Finset.prod_insert (by simp)]
  have hshift : (∏ m ∈ Finset.Icc 2 M,
      (Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) =
      Polynomial.C (qVar ^ (2 * (M - 1))) *
        ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1))) := by
    have hbij : (∏ m ∈ Finset.Icc 2 M,
        (Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) =
        ∏ m ∈ Finset.Icc 1 (M - 1),
          (Polynomial.C (qVar ^ 2) * (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) := by
      refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Icc] at hm1 hm2; omega
      · intro m hm; refine ⟨m + 1, ?_, by omega⟩; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hexp : 2 * m - 1 = 2 + (2 * (m - 1) - 1) := by omega
        rw [hexp, pow_add, map_mul]
        ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, ← map_pow, ← pow_mul]
    have hcard : M - 1 + 1 - 1 = M - 1 := by omega
    rw [hcard]
  rw [hshift]
  have h1 : Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * 1 - 1)) =
      Polynomial.C qVar * (1 + Polynomial.C qVar * ZVar) := by
    have : (2 * 1 - 1 : ℕ) = 1 := rfl
    rw [this, pow_one, sq, map_mul]
    ring
  rw [h1]
  have hA : PmatA M = (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
      ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1))) := by
    unfold PmatA
    rw [hsplitM, Finset.prod_insert (by simp; omega)]
  rw [hA]
  have hexp : Polynomial.C qVar * Polynomial.C (qVar ^ (2 * (M - 1))) =
      Polynomial.C (qVar ^ (2 * M - 1)) := by
    rw [← map_mul, ← pow_succ']
    congr 2; omega
  calc (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
        (Polynomial.C qVar * (1 + Polynomial.C qVar * ZVar) *
          (Polynomial.C (qVar ^ (2 * (M - 1))) *
            ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))))
      = (Polynomial.C qVar * Polynomial.C (qVar ^ (2 * (M - 1)))) * (1 + Polynomial.C qVar * ZVar) *
          ((ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
            ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) := by ring
    _ = _ := by rw [hexp]

private lemma PmatB_func_eq {M : ℕ} (hM : 1 ≤ M) :
    (1 + Polynomial.C qVar * ZVar) * (PmatB M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) * PmatB M := by
  have hcomp : (PmatB M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      ∏ m ∈ Finset.Icc 2 (M + 1), (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar) := by
    unfold PmatB
    rw [Polynomial.prod_comp]
    refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro m1 _ m2 _ heq; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      simp only [ZVar, Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp]
      have hexp : 2 * (m + 1) - 1 = (2 * m - 1) + 2 := by omega
      rw [hexp, pow_add, map_mul]
      ring
  rw [hcomp]
  have hsplit1 : Finset.Icc 1 (M + 1) = insert 1 (Finset.Icc 2 (M + 1)) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplitM : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hL : (1 + Polynomial.C qVar * ZVar) *
      ∏ m ∈ Finset.Icc 2 (M + 1), (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar) =
      ∏ m ∈ Finset.Icc 1 (M + 1), (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar) := by
    rw [hsplit1, Finset.prod_insert (by simp)]
    have : (2 * 1 - 1 : ℕ) = 1 := rfl
    rw [this, pow_one]
  rw [hL, hsplitM, Finset.prod_insert (by simp)]
  have : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  rw [this]
  rfl

private lemma Pmat_func_eq {M : ℕ} (hM : 1 ≤ M) :
    (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) * (Pmat M).comp (Polynomial.C (qVar ^ 2) * ZVar) =
      Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) * Pmat M := by
  unfold Pmat
  rw [Polynomial.mul_comp, ← mul_assoc, PmatA_func_eq hM]
  calc Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C qVar * ZVar) * PmatA M *
        (PmatB M).comp (Polynomial.C (qVar ^ 2) * ZVar)
      = Polynomial.C (qVar ^ (2 * M - 1)) * PmatA M *
          ((1 + Polynomial.C qVar * ZVar) * (PmatB M).comp (Polynomial.C (qVar ^ 2) * ZVar)) := by ring
    _ = Polynomial.C (qVar ^ (2 * M - 1)) * PmatA M *
          ((1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) * PmatB M) := by rw [PmatB_func_eq hM]
    _ = _ := by ring

private lemma Pmat_deg_and_top (M : ℕ) :
    (Pmat M).natDegree ≤ 2 * M ∧ (Pmat M).coeff (2 * M) = qVar ^ (M ^ 2) := by
  induction M with
  | zero =>
    have h0 : Pmat 0 = 1 := by simp [Pmat, PmatA, PmatB]
    rw [h0]; simp
  | succ M ih =>
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep : Pmat (M + 1) =
        Pmat M * ((ZVar + Polynomial.C (qVar ^ (2 * M + 1))) *
          (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar)) := by
      unfold Pmat PmatA PmatB
      rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
      rw [this]
      ring
    set f : Polynomial QPoly := (ZVar + Polynomial.C (qVar ^ (2 * M + 1))) *
      (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar)
    have hf_eq : f = Polynomial.C (qVar ^ (2 * M + 1)) * ZVar ^ 2 +
        Polynomial.C (1 + qVar ^ (2 * M + 1) * qVar ^ (2 * M + 1)) * ZVar +
        Polynomial.C (qVar ^ (2 * M + 1)) := by
      dsimp only [f]
      simp only [map_add, map_one, map_mul]
      ring
    have hf_deg : f.natDegree ≤ 2 := by
      rw [hf_eq]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [ZVar])
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [ZVar])
    have hf_top : f.coeff 2 = qVar ^ (2 * M + 1) := by
      rw [hf_eq, Polynomial.coeff_add, Polynomial.coeff_add,
        show ZVar = Polynomial.X from rfl, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    rw [hstep]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by omega), ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Pmat M).coeff i * f.coeff j)]
    have hterm : ∀ i ∈ Finset.range (2 * (M + 1) + 1),
        (Pmat M).coeff i * f.coeff (2 * (M + 1) - i) =
          if i = 2 * M then (Pmat M).coeff (2 * M) * f.coeff 2 else 0 := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases heq : i = 2 * M
      · subst heq
        have hsub : 2 * (M + 1) - 2 * M = 2 := by omega
        simp [hsub]
      · rw [if_neg heq]
        by_cases hgt : 2 * M < i
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ih.1 hgt), zero_mul]
        · have hgt2 : 2 < 2 * (M + 1) - i := by omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_deg hgt2), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ (2 * M)]
    have hmem : 2 * M ∈ Finset.range (2 * (M + 1) + 1) := Finset.mem_range.mpr (by omega)
    rw [if_pos hmem, ih.2, hf_top, ← pow_add]
    congr 1; ring

private lemma Pmat_coeff_rec {M j : ℕ} (hM : 1 ≤ M) (hj : j < 2 * M) :
    qVar ^ (2 * j) * (1 - qVar ^ (2 * (2 * M - j))) * (Pmat M).coeff j =
      qVar ^ (2 * M - 1) * (1 - qVar ^ (2 * (j + 1))) * (Pmat M).coeff (j + 1) := by
  have h := congrArg (fun p : Polynomial QPoly => p.coeff (j + 1)) (Pmat_func_eq hM)
  have hL : ((ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
      (Pmat M).comp (Polynomial.C (qVar ^ 2) * ZVar)).coeff (j + 1) =
      qVar ^ (2 * j) * (Pmat M).coeff j +
        qVar ^ (2 * M - 1) * qVar ^ (2 * j + 2) * (Pmat M).coeff (j + 1) := by
    rw [add_mul, Polynomial.coeff_add, show ZVar = Polynomial.X from rfl,
      Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X, ← pow_mul, ← pow_mul]
    have h1 : 2 * (j + 1) = 2 * j + 2 := by omega
    rw [h1]
    ring
  have hR : (Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) *
      Pmat M).coeff (j + 1) =
      qVar ^ (2 * M - 1) * (Pmat M).coeff (j + 1) +
        qVar ^ (2 * M - 1) * qVar ^ (2 * M + 1) * (Pmat M).coeff j := by
    have hrew : Polynomial.C (qVar ^ (2 * M - 1)) * (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar) *
        Pmat M =
        Polynomial.C (qVar ^ (2 * M - 1)) * Pmat M +
          Polynomial.C (qVar ^ (2 * M - 1) * qVar ^ (2 * M + 1)) * (Polynomial.X * Pmat M) := by
      rw [map_mul]; simp only [ZVar]; ring
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul]
  rw [hL, hR] at h
  have hexp1 : qVar ^ (2 * j) * qVar ^ (2 * (2 * M - j)) =
      qVar ^ (2 * M - 1) * qVar ^ (2 * M + 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hexp2 : qVar ^ (2 * (j + 1)) = qVar ^ (2 * j + 2) := rfl
  rw [mul_sub, mul_one, sub_mul, mul_sub, mul_one, sub_mul, hexp1, hexp2]
  linear_combination h

private lemma Pmat_coeff_Qprod (M j : ℕ) (hj : j ≤ 2 * M) :
    (Pmat M).coeff j * Qprod (2 * M - j) * Qprod j =
      qVar ^ (((j : ℤ) - (M : ℤ)).natAbs ^ 2) * Qprod (2 * M) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * M - j := ⟨2 * M - j, rfl⟩
  induction d generalizing j with
  | zero =>
    have hjM : j = 2 * M := by omega
    subst hjM
    have hsub : 2 * M - 2 * M = 0 := Nat.sub_self _
    have habs : ((2 * M : ℕ) - (M : ℤ)).natAbs = M := by omega
    rw [hsub, habs, (Pmat_deg_and_top M).2]
    have hQ0 : Qprod 0 = 1 := by simp [Qprod]
    rw [hQ0, mul_one]
  | succ d ih =>
    have hM1 : 1 ≤ M := by omega
    have hjlt : j < 2 * M := by omega
    have hnext := ih (j + 1) (by omega) (by omega)
    have hrec := Pmat_coeff_rec hM1 hjlt
    have h2Mj : 2 * M - j = (2 * M - (j + 1)) + 1 := by omega
    have hq_ne : qVar ^ (2 * j) * (1 - qVar ^ (2 * (2 * M - j))) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) (one_sub_qVar_pow_ne_zero (by omega))
    apply mul_left_cancel₀ hq_ne
    have hQ1 : Qprod (2 * M - j) = Qprod (2 * M - (j + 1)) * (1 - qVar ^ (2 * (2 * M - j))) := by
      rw [h2Mj, Qprod_succ]
    have hQ2 : Qprod (j + 1) = Qprod j * (1 - qVar ^ (2 * (j + 1))) := Qprod_succ j
    have hexp : 2 * j + ((j : ℤ) - (M : ℤ)).natAbs ^ 2 =
        (2 * M - 1) + (((j + 1 : ℕ) : ℤ) - (M : ℤ)).natAbs ^ 2 := by
      have h2M : 1 ≤ 2 * M := by omega
      zify [h2M]
      rw [sq_abs, sq_abs]
      ring
    calc qVar ^ (2 * j) * (1 - qVar ^ (2 * (2 * M - j))) *
          ((Pmat M).coeff j * Qprod (2 * M - j) * Qprod j)
        = (qVar ^ (2 * j) * (1 - qVar ^ (2 * (2 * M - j))) * (Pmat M).coeff j) *
            Qprod (2 * M - j) * Qprod j := by ring
      _ = (qVar ^ (2 * M - 1) * (1 - qVar ^ (2 * (j + 1))) * (Pmat M).coeff (j + 1)) *
            (Qprod (2 * M - (j + 1)) * (1 - qVar ^ (2 * (2 * M - j)))) * Qprod j := by
          rw [hrec, hQ1]
      _ = qVar ^ (2 * M - 1) * (1 - qVar ^ (2 * (2 * M - j))) *
            ((Pmat M).coeff (j + 1) * Qprod (2 * M - (j + 1)) *
              (Qprod j * (1 - qVar ^ (2 * (j + 1))))) := by ring
      _ = qVar ^ (2 * M - 1) * (1 - qVar ^ (2 * (2 * M - j))) *
            (qVar ^ ((((j + 1 : ℕ) : ℤ) - (M : ℤ)).natAbs ^ 2) * Qprod (2 * M)) := by
          rw [← hQ2, hnext]
      _ = (qVar ^ (2 * M - 1) * qVar ^ ((((j + 1 : ℕ) : ℤ) - (M : ℤ)).natAbs ^ 2)) *
            (1 - qVar ^ (2 * (2 * M - j))) * Qprod (2 * M) := by ring
      _ = (qVar ^ (2 * j) * qVar ^ (((j : ℤ) - (M : ℤ)).natAbs ^ 2)) *
            (1 - qVar ^ (2 * (2 * M - j))) * Qprod (2 * M) := by
          rw [← pow_add, ← pow_add, hexp]
      _ = _ := by ring

private lemma Qprod_mul_Pmat_coeff (M j : ℕ) (hj : j ≤ 2 * M) :
    let r := ((j : ℤ) - (M : ℤ)).natAbs
    Qprod M * (Pmat M).coeff j =
      qVar ^ (r ^ 2) *
        (∏ i ∈ Finset.Icc (M - r + 1) M, (1 - qVar ^ (2 * i))) *
        (∏ i ∈ Finset.Icc (M + r + 1) (2 * M), (1 - qVar ^ (2 * i))) := by
  intro r
  have hrM : r ≤ M := by dsimp only [r]; omega
  have hpair : Qprod (2 * M - j) * Qprod j = Qprod (M - r) * Qprod (M + r) := by
    by_cases hle : j ≤ M
    · have h1 : M - r = j := by dsimp only [r]; omega
      have h2 : M + r = 2 * M - j := by dsimp only [r]; omega
      rw [h1, h2, mul_comm]
    · have h1 : M - r = 2 * M - j := by dsimp only [r]; omega
      have h2 : M + r = j := by dsimp only [r]; omega
      rw [h1, h2]
  have hbase := Pmat_coeff_Qprod M j hj
  rw [mul_assoc, hpair] at hbase
  have hne : Qprod (M - r) * Qprod (M + r) ≠ 0 :=
    mul_ne_zero (Qprod_ne_zero _) (Qprod_ne_zero _)
  apply mul_left_cancel₀ hne
  have hQM := Qprod_split (a := M - r) (b := M) (by omega)
  have hQ2M := Qprod_split (a := M + r) (b := 2 * M) (by omega)
  calc Qprod (M - r) * Qprod (M + r) * (Qprod M * (Pmat M).coeff j)
      = Qprod M * ((Pmat M).coeff j * (Qprod (M - r) * Qprod (M + r))) := by ring
    _ = Qprod M * (qVar ^ (r ^ 2) * Qprod (2 * M)) := by rw [hbase]
    _ = (Qprod (M - r) * ∏ i ∈ Finset.Icc (M - r + 1) M, (1 - qVar ^ (2 * i))) *
          (qVar ^ (r ^ 2) *
            (Qprod (M + r) * ∏ i ∈ Finset.Icc (M + r + 1) (2 * M), (1 - qVar ^ (2 * i)))) := by
        rw [hQM, hQ2M]
    _ = _ := by ring

-- Formal specialization of finite JTP with sign parameter to PowerSeries ℚ

private noncomputable def evalPow (a : ℕ) : QPoly →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom (PowerSeries ℚ)) ((PowerSeries.X : PowerSeries ℚ) ^ a)

private lemma evalPow_qVar (a : ℕ) : evalPow a qVar = (PowerSeries.X : PowerSeries ℚ) ^ a := by
  simp [evalPow, qVar]

private lemma evalPow_one_sub (a d : ℕ) :
    evalPow a (1 - qVar ^ d) = 1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * d) := by
  rw [map_sub, map_one, map_pow, evalPow_qVar, ← pow_mul]

private noncomputable def jtpProdSgn (sgn : ℚ) (a b M : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.Icc 1 M,
    ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m)) *
      (1 + PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a - b)) *
      (1 + PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a + b)))

private lemma jtp_coeff_sgn {sgn : ℚ} (hsgn : sgn = 1 ∨ sgn = -1) {a b N M d : ℕ}
    (ha : 1 ≤ a) (hba : b < a) (hM : 2 * N + 2 ≤ M) (hd : d ≤ N) :
    PowerSeries.coeff d (jtpProdSgn sgn a b M) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        if (a : ℤ) * k ^ 2 + (b : ℤ) * k = (d : ℤ) then sgn ^ k.natAbs else 0 := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_pow_sq : ∀ n : ℕ, sgn ^ n * sgn ^ n = 1 := fun n => by
    rw [← pow_add, ← two_mul, pow_mul, hsgn2, one_pow]
  let φ : Polynomial QPoly →+* PowerSeries ℚ :=
    Polynomial.eval₂RingHom (evalPow a) (PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ b)
  have hX : φ ZVar = PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ b :=
    Polynomial.eval₂_X _ _
  have hLHS : φ (Polynomial.C (Qprod M) * Pmat M) =
      PowerSeries.C (sgn ^ M) * (PowerSeries.X : PowerSeries ℚ) ^ (M * b) *
        jtpProdSgn sgn a b M := by
    rw [map_mul, show φ (Polynomial.C (Qprod M)) = evalPow a (Qprod M) from Polynomial.eval₂_C _ _]
    unfold Qprod Pmat PmatA PmatB jtpProdSgn
    rw [map_prod, map_mul, map_prod, map_prod]
    have hA : (∏ m ∈ Finset.Icc 1 M, φ (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) =
        PowerSeries.C (sgn ^ M) * (PowerSeries.X : PowerSeries ℚ) ^ (M * b) *
          ∏ m ∈ Finset.Icc 1 M,
            (1 + PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a - b)) := by
      have hterm : ∀ m ∈ Finset.Icc 1 M,
          φ (ZVar + Polynomial.C (qVar ^ (2 * m - 1))) =
            PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ b *
              (1 + PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a - b)) := by
        intro m hm
        have hm1 := (Finset.mem_Icc.mp hm).1
        rw [map_add, hX,
          show φ (Polynomial.C (qVar ^ (2 * m - 1))) = evalPow a (qVar ^ (2 * m - 1)) from
            Polynomial.eval₂_C _ _,
          map_pow, evalPow_qVar, ← pow_mul]
        have hexp : b + (2 * a * m - a - b) = a * (2 * m - 1) := by
          have : 2 * a * m ≥ a + b := by nlinarith
          have : a * (2 * m - 1) = 2 * a * m - a := by
            rw [Nat.mul_sub_left_distrib, mul_one]; ring_nf
          omega
        calc PowerSeries.C sgn * PowerSeries.X ^ b + PowerSeries.X ^ (a * (2 * m - 1))
            = PowerSeries.C sgn * PowerSeries.X ^ b +
                PowerSeries.C (sgn * sgn) * (PowerSeries.X ^ b * PowerSeries.X ^ (2 * a * m - a - b)) := by
              rw [← pow_add, hexp, show sgn * sgn = 1 from by rw [← sq, hsgn2], map_one, one_mul]
          _ = _ := by rw [map_mul]; ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
        mul_pow, ← map_pow, ← pow_mul]
      have hcard : M + 1 - 1 = M := by omega
      rw [hcard, mul_comm b M]
    have hB : (∏ m ∈ Finset.Icc 1 M, φ (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar)) =
        ∏ m ∈ Finset.Icc 1 M,
          (1 + PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a + b)) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm1 := (Finset.mem_Icc.mp hm).1
      rw [map_add, map_one, map_mul, hX,
        show φ (Polynomial.C (qVar ^ (2 * m - 1))) = evalPow a (qVar ^ (2 * m - 1)) from
          Polynomial.eval₂_C _ _,
        map_pow, evalPow_qVar, ← pow_mul]
      have hexp : a * (2 * m - 1) = 2 * a * m - a := by
        rw [Nat.mul_sub_left_distrib, mul_one]; ring_nf
      rw [← mul_assoc, mul_comm (PowerSeries.X ^ (a * (2 * m - 1))) (PowerSeries.C sgn),
        mul_assoc, ← pow_add, hexp]
    have hQ : (∏ i ∈ Finset.Icc 1 M, evalPow a (1 - qVar ^ (2 * i))) =
        ∏ m ∈ Finset.Icc 1 M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m)) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [evalPow_one_sub]
      congr 2; ring
    rw [hA, hB, hQ]
    simp only [Finset.prod_mul_distrib]
    ring
  have hRHS : φ (Polynomial.C (Qprod M) * Pmat M) =
      ∑ j ∈ Finset.range (2 * M + 1),
        evalPow a (Qprod M * (Pmat M).coeff j) *
          (PowerSeries.C (sgn ^ j) * (PowerSeries.X : PowerSeries ℚ) ^ (j * b)) := by
    have hdeg : (Polynomial.C (Qprod M) * Pmat M).natDegree ≤ 2 * M :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (Pmat_deg_and_top M).1
    have hsum := Polynomial.as_sum_range' (Polynomial.C (Qprod M) * Pmat M) (2 * M + 1) (by omega)
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      show φ (Polynomial.C ((Polynomial.C (Qprod M) * Pmat M).coeff j)) =
        evalPow a ((Polynomial.C (Qprod M) * Pmat M).coeff j) from Polynomial.eval₂_C _ _,
      show φ Polynomial.X = PowerSeries.C sgn * (PowerSeries.X : PowerSeries ℚ) ^ b from hX,
      Polynomial.coeff_C_mul, mul_pow, ← map_pow, ← pow_mul, mul_comm b j]
  have hcoeff := congrArg (fun p => sgn ^ M * PowerSeries.coeff (M * b + d) p) (hLHS.symm.trans hRHS)
  have hLval : sgn ^ M * PowerSeries.coeff (M * b + d)
      (PowerSeries.C (sgn ^ M) * (PowerSeries.X : PowerSeries ℚ) ^ (M * b) *
        jtpProdSgn sgn a b M) = PowerSeries.coeff d (jtpProdSgn sgn a b M) := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hle0 : M * b ≤ M * b + d := by omega
    rw [if_pos hle0, Nat.add_sub_cancel_left, ← mul_assoc, hsgn_pow_sq M, one_mul]
  rw [hLval, map_sum, Finset.mul_sum] at hcoeff
  rw [hcoeff]
  have hterm_val : ∀ j ∈ Finset.range (2 * M + 1),
      sgn ^ M * PowerSeries.coeff (M * b + d)
        (evalPow a (Qprod M * (Pmat M).coeff j) *
          (PowerSeries.C (sgn ^ j) * (PowerSeries.X : PowerSeries ℚ) ^ (j * b))) =
      if (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) = (d : ℤ)
      then sgn ^ ((j : ℤ) - (M : ℤ)).natAbs else 0 := by
    intro j hj
    have hjle : j ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set r := ((j : ℤ) - (M : ℤ)).natAbs
    have hrM : r ≤ M := by dsimp only [r]; omega
    rw [Qprod_mul_Pmat_coeff M j hjle]
    simp only [map_mul, map_pow, evalPow_qVar, ← pow_mul, map_prod, evalPow_one_sub]
    set P1 : PowerSeries ℚ :=
      ∏ i ∈ Finset.Icc (M - r + 1) M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (2 * i)))
    set P2 : PowerSeries ℚ :=
      ∏ i ∈ Finset.Icc (M + r + 1) (2 * M), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (2 * i)))
    have hrew : (PowerSeries.X : PowerSeries ℚ) ^ (a * r ^ 2) * P1 * P2 *
        (PowerSeries.C sgn ^ j * (PowerSeries.X : PowerSeries ℚ) ^ (j * b)) =
        PowerSeries.C (sgn ^ j) * ((PowerSeries.X : PowerSeries ℚ) ^ (a * r ^ 2 + j * b) *
          (P1 * P2)) := by
      rw [map_pow, pow_add]; ring
    rw [hrew, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    have hsgn_eq : sgn ^ M * sgn ^ j = sgn ^ r := by
      have heven : ∃ t : ℕ, M + j = r + 2 * t := by
        dsimp only [r]
        by_cases hle : M ≤ j
        · exact ⟨M, by omega⟩
        · exact ⟨j, by omega⟩
      rcases heven with ⟨t, ht⟩
      calc sgn ^ M * sgn ^ j = sgn ^ (M + j) := (pow_add sgn M j).symm
        _ = sgn ^ (r + 2 * t) := by rw [ht]
        _ = sgn ^ r * (sgn ^ 2) ^ t := by rw [pow_add, pow_mul]
        _ = sgn ^ r := by rw [hsgn2, one_pow, mul_one]
    have hquad_eq : ((a * r ^ 2 + j * b : ℕ) : ℤ) =
        (M * b : ℕ) + ((a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ))) := by
      have hsq : (r : ℤ) ^ 2 = ((j : ℤ) - (M : ℤ)) ^ 2 := Int.natAbs_sq _
      push_cast; rw [hsq]; ring
    have hquad_ge : (r : ℤ) ≤ (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) := by
      have hsq : (r : ℤ) ^ 2 = ((j : ℤ) - (M : ℤ)) ^ 2 := Int.natAbs_sq _
      have habs : -((r : ℤ)) ≤ (j : ℤ) - (M : ℤ) := neg_le_of_abs_le (by simp [r])
      rw [← hsq]
      have h1 : (b : ℤ) * (-(r : ℤ)) ≤ (b : ℤ) * ((j : ℤ) - (M : ℤ)) :=
        mul_le_mul_of_nonneg_left habs (by omega)
      have hab : (b : ℤ) + 1 ≤ (a : ℤ) := by omega
      have hb0 : (0 : ℤ) ≤ (b : ℤ) := by omega
      rcases eq_or_ne r 0 with hr0 | hr0
      · rw [hr0] at h1 ⊢; simp at h1 ⊢; linarith
      · have hr1 : (1 : ℤ) ≤ (r : ℤ) := by omega
        have h2 : ((b : ℤ) + 1) * (r : ℤ) ^ 2 ≤ (a : ℤ) * (r : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_right hab (sq_nonneg _)
        have h3 : (r : ℤ) ≤ (r : ℤ) ^ 2 := by nlinarith
        have h4 : (b : ℤ) * (r : ℤ) ≤ (b : ℤ) * (r : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 hb0
        linarith
    by_cases hrN : r ≤ N
    · have hP1 : AgreeUpTo d P1 1 := agree_prod_one_sub_high _ _ fun i hi => by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hiN : N + 3 ≤ i := by omega
        nlinarith
      have hP2 : AgreeUpTo d P2 1 := agree_prod_one_sub_high _ _ fun i hi => by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hiN : N + 3 ≤ i := by omega
        nlinarith
      have hP12 : AgreeUpTo d (P1 * P2) 1 := by
        have h := agree_mul_right P2 hP1
        rw [one_mul] at h
        exact agree_trans h hP2
      split_ifs with hle hEq
      · have hsub_le : M * b + d - (a * r ^ 2 + j * b) ≤ d := by omega
        rw [hP12 _ hsub_le, PowerSeries.coeff_one]
        have hz : M * b + d - (a * r ^ 2 + j * b) = 0 := by omega
        simp only [if_pos hz, mul_one]
        exact hsgn_eq
      · have hsub_le : M * b + d - (a * r ^ 2 + j * b) ≤ d := by omega
        rw [hP12 _ hsub_le, PowerSeries.coeff_one]
        have hnz : M * b + d - (a * r ^ 2 + j * b) ≠ 0 := by omega
        simp [hnz]
      · exfalso; omega
      · simp
    · have hnotle : ¬ (a * r ^ 2 + j * b ≤ M * b + d) := by omega
      have hneq : (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) ≠ (d : ℤ) := by
        omega
      rw [if_neg hnotle, mul_zero, mul_zero, if_neg hneq]
  rw [Finset.sum_congr rfl hterm_val]
  refine Finset.sum_bij (fun j _ => (j : ℤ) - (M : ℤ)) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [Finset.mem_Icc]; omega
  · intro j1 _ j2 _ heq; omega
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    refine ⟨(k + (M : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j _; rfl

-- Part 2B: Corollaries of JTP (phiNeg-fProd relation and Euler PNT)

private lemma agree_jtp_phiNeg {s N M : ℕ} (hs : 1 ≤ s) (hM : 2 * N + 2 ≤ M) :
    AgreeUpTo N (jtpProdSgn (-1) s 0 M) (i2q (phiNeg s M)) := by
  intro d hd
  rw [jtp_coeff_sgn (Or.inr rfl) hs (by omega) hM hd, i2q_coeff]
  have hphiZ : PowerSeries.coeff (R := ℤ) d (phiNeg s M) =
      (if d = 0 then (1 : ℤ) else 0) +
        2 * ∑ k ∈ Finset.Icc 1 M,
          if s * k ^ 2 = d then (-1 : ℤ) ^ k else 0 := by
    unfold phiNeg
    rw [map_add, PowerSeries.coeff_one,
      show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    by_cases hle : s * k ^ 2 ≤ d
    · rw [if_pos hle, show (-1 : PowerSeries ℤ) = PowerSeries.C (-1) from
          (map_neg (PowerSeries.C (R := ℤ)) 1).symm,
        ← map_pow, PowerSeries.coeff_C]
      by_cases heq : s * k ^ 2 = d
      · simp [heq]
      · have hnz : d - s * k ^ 2 ≠ 0 := by omega
        simp [heq, hnz]
    · rw [if_neg hle, if_neg (by omega)]
  have hphi : ((PowerSeries.coeff (R := ℤ) d (phiNeg s M) : ℤ) : ℚ) =
      (if d = 0 then (1 : ℚ) else 0) +
        2 * ∑ k ∈ Finset.Icc 1 M,
          if s * k ^ 2 = d then (-1 : ℚ) ^ k else 0 := by
    rw [hphiZ]
    push_cast
    rfl
  rw [hphi]
  have hsplit : Finset.Icc (-(M : ℤ)) M =
      insert 0 (Finset.Icc 1 (M : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-1)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj0 : (0 : ℤ) ∉ Finset.Icc 1 (M : ℤ) ∪ Finset.Icc (-(M : ℤ)) (-1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj12 : Disjoint (Finset.Icc 1 (M : ℤ)) (Finset.Icc (-(M : ℤ)) (-1)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert hdisj0, Finset.sum_union hdisj12]
  simp only [zero_pow (by omega : 2 ≠ 0), mul_zero, add_zero, Int.natAbs_zero, pow_zero]
  have h0 : (if (0 : ℤ) = (d : ℤ) then (1 : ℚ) else 0) = if d = 0 then 1 else 0 := by
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [if_neg (by omega), if_neg hd0]
  have hsum1 : ∑ k ∈ Finset.Icc 1 (M : ℤ),
      (if (s : ℤ) * k ^ 2 + (0 : ℕ) * k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) =
      ∑ k ∈ Finset.Icc 1 M, if s * k ^ 2 = d then (-1 : ℚ) ^ k else 0 := by
    refine Finset.sum_bij (fun k _ => k.natAbs) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨(k : ℤ), by simp [hk.1, hk.2], by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkn : (k.natAbs : ℤ) = k := by omega
      have heq : ((s : ℤ) * k ^ 2 + (0 : ℕ) * k = (d : ℤ)) ↔ s * k.natAbs ^ 2 = d := by
        rw [← hkn]; norm_cast; simp
      simp only [heq]
  have hsum2 : ∑ k ∈ Finset.Icc (-(M : ℤ)) (-1),
      (if (s : ℤ) * k ^ 2 + (0 : ℕ) * k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) =
      ∑ k ∈ Finset.Icc 1 M, if s * k ^ 2 = d then (-1 : ℚ) ^ k else 0 := by
    refine Finset.sum_bij (fun k _ => k.natAbs) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Icc] at hk1 hk2; omega
    · intro k hk; simp only [Finset.mem_Icc] at hk; exact ⟨-(k : ℤ), by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      have hkn : (k.natAbs : ℤ) = -k := by omega
      have hsq : k ^ 2 = (k.natAbs : ℤ) ^ 2 := by rw [hkn]; ring
      have heq : ((s : ℤ) * k ^ 2 + (0 : ℕ) * k = (d : ℤ)) ↔ s * k.natAbs ^ 2 = d := by
        rw [hsq, Nat.cast_zero, zero_mul, add_zero]
        exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      simp only [heq]
  rw [h0, hsum1, hsum2]
  ring

private lemma prod_Icc_two_mul_split (M : ℕ) (g : ℕ → PowerSeries ℚ) :
    ∏ m ∈ Finset.Icc 1 (2 * M), g m =
      (∏ m ∈ Finset.range M, g (2 * m + 2)) * ∏ m ∈ Finset.range M, g (2 * m + 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (2 * M)) (fun m => m % 2 = 0)]
  congr 1
  · refine Finset.prod_bij (fun m _ => m / 2 - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_filter, Finset.mem_Icc] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      exact ⟨2 * m + 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      congr 1; omega
  · refine Finset.prod_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_filter, Finset.mem_Icc] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      exact ⟨2 * m + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      congr 1; omega

private lemma jtpProdSgn_phi_mul_fProd (s M : ℕ) :
    jtpProdSgn (-1) s 0 M * fProd (2 * s) M = fProd s (2 * M) ^ 2 := by
  unfold jtpProdSgn fProd
  rw [prod_Icc_two_mul_split M (fun m => 1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * m)), mul_pow]
  have hIcc_range : ∀ g : ℕ → PowerSeries ℚ,
      (∏ m ∈ Finset.Icc 1 M, g (m - 1)) = ∏ m ∈ Finset.range M, g m := by
    intro g
    refine Finset.prod_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_Icc] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm; exact ⟨m + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  have hL1 : (∏ m ∈ Finset.Icc 1 M,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * s * m)) *
        (1 + PowerSeries.C (-1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (2 * s * m - s - 0)) *
        (1 + PowerSeries.C (-1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (2 * s * m - s + 0)))) =
      ∏ m ∈ Finset.range M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (2 * m + 2))) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (2 * m + 1))) ^ 2) := by
    rw [← hIcc_range (fun m =>
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (2 * m + 2))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (2 * m + 1))) ^ 2)]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have h2sm : 2 * s * m = s * (2 * (m - 1) + 2) := by
      calc 2 * s * m = s * (2 * m) := by ring
        _ = s * (2 * (m - 1) + 2) := by congr 1; omega
    have h1 : 2 * s * m - s - 0 = s * (2 * (m - 1) + 1) := by
      have ha : s * (2 * (m - 1) + 1) = 2 * s * m - s := by
        calc s * (2 * (m - 1) + 1) = s * (2 * m - 1) := by congr 1; omega
          _ = s * (2 * m) - s * 1 := Nat.mul_sub_left_distrib _ _ _
          _ = 2 * s * m - s := by ring_nf
      omega
    have h2 : 2 * s * m - s + 0 = s * (2 * (m - 1) + 1) := by omega
    rw [h2, h1, h2sm]
    simp only [map_neg, map_one]
    ring
  have hL2 : (∏ m ∈ Finset.Icc 1 M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * s * m))) =
      ∏ m ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (2 * m + 2))) := by
    rw [← hIcc_range (fun m => 1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (2 * m + 2)))]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    congr 2
    calc 2 * s * m = s * (2 * m) := by ring
      _ = s * (2 * (m - 1) + 2) := by congr 1; omega
  rw [hL1, hL2, ← Finset.prod_mul_distrib, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  ring

private lemma agree_phiNeg_fProd {s N M : ℕ} (hs : 1 ≤ s) (hM : 2 * N + 2 ≤ M) :
    AgreeUpTo N (i2q (phiNeg s M) * fProd (2 * s) M) (fProd s (2 * M) ^ 2) := by
  have h := agree_mul_right (fProd (2 * s) M) (agree_symm (agree_jtp_phiNeg hs hM))
  rw [jtpProdSgn_phi_mul_fProd] at h
  exact h

private lemma jtpProdSgn_euler_eq (s M : ℕ) :
    jtpProdSgn (-1) (3 * s) s M = fProd (2 * s) (3 * M) := by
  unfold jtpProdSgn fProd
  have hpart : (∏ m ∈ Finset.Icc 1 M,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * (3 * s) * m)) *
        (1 + PowerSeries.C (-1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (2 * (3 * s) * m - 3 * s - s)) *
        (1 + PowerSeries.C (-1 : ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ (2 * (3 * s) * m - 3 * s + s)))) =
      ∏ m ∈ Finset.Icc 1 M, ∏ j ∈ Finset.Icc 0 2,
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * s * (3 * m - j))) := by
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hIcc : Finset.Icc 0 2 = ({0, 1, 2} : Finset ℕ) := by decide
    rw [hIcc, Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have e0 : 2 * (3 * s) * m = 2 * s * (3 * m - 0) := by
      rw [Nat.sub_zero]; ring
    have e1 : 2 * (3 * s) * m - 3 * s + s = 2 * s * (3 * m - 1) := by
      have h6 : 2 * (3 * s) * m = 6 * s * m := by ring
      have h3 : 3 * s ≤ 6 * s * m := by nlinarith
      have h2 : 2 * s * (3 * m - 1) = 6 * s * m - 2 * s := by
        calc 2 * s * (3 * m - 1) = 2 * s * (3 * m) - 2 * s * 1 := Nat.mul_sub_left_distrib _ _ _
          _ = 6 * s * m - 2 * s := by ring_nf
      omega
    have e2 : 2 * (3 * s) * m - 3 * s - s = 2 * s * (3 * m - 2) := by
      have h6 : 2 * (3 * s) * m = 6 * s * m := by ring
      have h2 : 2 * s * (3 * m - 2) = 6 * s * m - 4 * s := by
        calc 2 * s * (3 * m - 2) = 2 * s * (3 * m) - 2 * s * 2 := Nat.mul_sub_left_distrib _ _ _
          _ = 6 * s * m - 4 * s := by ring_nf
      omega
    rw [e2, e1, e0]
    simp only [map_neg, map_one]
    ring
  rw [hpart, ← Finset.prod_product']
  refine Finset.prod_bij (fun p _ => 3 * p.1 - p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
    omega
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, Finset.mem_Icc] at hp1 hp2
    ext <;> omega
  · intro x hx
    simp only [Finset.mem_Icc] at hx
    refine ⟨((x + 2) / 3, 2 - (x + 2) % 3), ?_, by omega⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  · intro p _; rfl

private lemma coeff_fProd_euler {s N M d : ℕ} (hs : 1 ≤ s) (hM : 2 * N + 2 ≤ M) (hd : d ≤ N) :
    PowerSeries.coeff d (fProd (2 * s) (3 * M)) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        if (3 * s : ℤ) * k ^ 2 - (s : ℤ) * k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0 := by
  rw [← jtpProdSgn_euler_eq, jtp_coeff_sgn (Or.inr rfl) (by omega) (by omega) hM hd]
  refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro k1 _ k2 _ heq; omega
  · intro k hk; exact ⟨-k, by simp only [Finset.mem_Icc] at hk ⊢; omega, by omega⟩
  · intro k _
    have h1 : (↑(3 * s) : ℤ) * k ^ 2 + (s : ℤ) * k =
        (3 * (s : ℤ)) * (-k) ^ 2 - (s : ℤ) * (-k) := by push_cast; ring
    simp only [h1, Int.natAbs_neg]

-- Part 3: QPI specialization and Watson 5-dissection of fProd 2

private noncomputable def eulerP (r M : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d =>
    if d % 10 = r then
      ∑ k ∈ Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ)),
        if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0
    else 0

private lemma agree_fProd2_eulerP {N M : ℕ} (hM : 2 * N + 2 ≤ M) :
    AgreeUpTo N (fProd 2 (3 * M)) (eulerP 0 M + eulerP 2 M + eulerP 4 M) := by
  intro d hd
  rw [coeff_fProd_euler (s := 1) (by omega) hM hd]
  simp only [Nat.cast_one, mul_one, one_mul]
  have hsum_ext :
      (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) =
      ∑ k ∈ Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ)),
        if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0 := by
    refine Finset.sum_subset (fun x hx => by
      simp only [Finset.mem_Icc] at hx ⊢; omega) ?_
    intro k hk hknot
    simp only [Finset.mem_Icc] at hk hknot
    have hk_gt : M < k.natAbs := by omega
    have hsq : (N : ℤ) < 3 * k ^ 2 - k := by
      have : (2 * N + 3 : ℤ) ≤ k.natAbs := by omega
      have h1 : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      have h2 : k ≤ (k.natAbs : ℤ) := by omega
      nlinarith
    rw [if_neg (by omega)]
  rw [hsum_ext]
  have hmod : ∀ k : ℤ, (3 * k ^ 2 - k) % 10 = 0 ∨ (3 * k ^ 2 - k) % 10 = 2 ∨
      (3 * k ^ 2 - k) % 10 = 4 := by
    intro k
    have hk10 : k % 10 = 0 ∨ k % 10 = 1 ∨ k % 10 = 2 ∨ k % 10 = 3 ∨ k % 10 = 4 ∨
        k % 10 = 5 ∨ k % 10 = 6 ∨ k % 10 = 7 ∨ k % 10 = 8 ∨ k % 10 = 9 := by omega
    have hmod_eq : (3 * k ^ 2 - k) % 10 = (3 * (k % 10) ^ 2 - k % 10) % 10 := by
      have hsq : k ^ 2 % 10 = (k % 10) ^ 2 % 10 := by simp [sq, Int.mul_emod]
      omega
    rw [hmod_eq]
    rcases hk10 with h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
  rw [map_add, map_add]
  simp only [eulerP, PowerSeries.coeff_mk]
  have hcases : d % 10 = 0 ∨ d % 10 = 2 ∨ d % 10 = 4 ∨ (d % 10 ≠ 0 ∧ d % 10 ≠ 2 ∧ d % 10 ≠ 4) := by
    omega
  rcases hcases with h0 | h2 | h4 | hother
  · simp [h0]
  · simp [h2]
  · simp [h4]
  · simp only [hother.1, hother.2.1, hother.2.2, ↓reduceIte, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [if_neg]
    intro heq
    have hm := hmod k
    rw [heq] at hm
    omega

private lemma agree_eulerP2 {N M : ℕ} (hM : 2 * N + 2 ≤ M) :
    AgreeUpTo N (eulerP 2 M) (-(PowerSeries.X : PowerSeries ℚ) ^ 2 * fProd 50 (3 * M)) := by
  intro d hd
  rw [eulerP, PowerSeries.coeff_mk, neg_mul, map_neg, PowerSeries.coeff_X_pow_mul']
  by_cases hd2 : 2 ≤ d
  · rw [if_pos hd2, coeff_fProd_euler (s := 25) (by omega) hM (by omega)]
    push_cast
    by_cases hmod2 : d % 10 = 2
    · rw [if_pos hmod2, ← Finset.sum_neg_distrib]
      refine (Finset.sum_bij_ne_zero (fun j _ _ => 1 - 5 * j) ?_ ?_ ?_ ?_).symm
      · intro j hj hne
        simp only [Finset.mem_Icc] at hj
        by_cases heq : (75 : ℤ) * j ^ 2 - 25 * j = ((d - 2 : ℕ) : ℤ)
        · have hj_bound : j.natAbs ≤ N := by
            by_cases hjn : j.natAbs ≤ N
            · exact hjn
            · exfalso
              have h1 : (j.natAbs : ℤ) ^ 2 = j ^ 2 := Int.natAbs_sq j
              have h2 : j ≤ (j.natAbs : ℤ) := by omega
              have hN1 : (N + 1 : ℤ) ≤ j.natAbs := by omega
              have hleN : (75 : ℤ) * j ^ 2 - 25 * j ≤ (N : ℤ) := by
                push_cast [hd2] at heq; omega
              have hlow : 50 * (j.natAbs : ℤ) ≤ 75 * (j.natAbs : ℤ) ^ 2 - 25 * (j.natAbs : ℤ) := by
                nlinarith
              nlinarith
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · exfalso; apply hne; rw [if_neg heq, neg_zero]
      · intro j1 _ _ j2 _ _ heq
        omega
      · intro k hk hne
        simp only [Finset.mem_Icc] at hk
        by_cases heq : (3 : ℤ) * k ^ 2 - k = (d : ℤ)
        · have hkmod : k % 5 = 1 := by
            have : (3 * k ^ 2 - k) % 5 = 2 := by omega
            have hk5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
            have hm : (3 * k ^ 2 - k) % 5 = (3 * (k % 5) ^ 2 - k % 5) % 5 := by
              have : k ^ 2 % 5 = (k % 5) ^ 2 % 5 := by simp [sq, Int.mul_emod]
              omega
            rw [hm] at this
            rcases hk5 with h | h | h | h | h <;> rw [h] at this <;> simp_all
          have hkj : k = 1 - 5 * ((1 - k) / 5) := by omega
          have hsub : (75 : ℤ) * ((1 - k) / 5) ^ 2 - 25 * ((1 - k) / 5) = ((d - 2 : ℕ) : ℤ) := by
            push_cast [hd2]
            have hsq : (3 : ℤ) * k ^ 2 - k = 2 + (75 * ((1 - k) / 5) ^ 2 - 25 * ((1 - k) / 5)) := by
              conv_lhs => rw [hkj]
              ring
            linarith
          have hj_bound : ((1 - k) / 5).natAbs ≤ N := by
            by_cases hjn : ((1 - k) / 5).natAbs ≤ N
            · exact hjn
            · exfalso
              have h1 : (((1 - k) / 5).natAbs : ℤ) ^ 2 = ((1 - k) / 5) ^ 2 := Int.natAbs_sq _
              have h2 : (1 - k) / 5 ≤ (((1 - k) / 5).natAbs : ℤ) := by omega
              have hN1 : (N + 1 : ℤ) ≤ ((1 - k) / 5).natAbs := by omega
              have hleN : (75 : ℤ) * ((1 - k) / 5) ^ 2 - 25 * ((1 - k) / 5) ≤ (N : ℤ) := by
                push_cast [hd2] at hsub; omega
              have hlow : 50 * (((1 - k) / 5).natAbs : ℤ) ≤
                  75 * (((1 - k) / 5).natAbs : ℤ) ^ 2 - 25 * (((1 - k) / 5).natAbs : ℤ) := by
                nlinarith
              nlinarith
          refine ⟨(1 - k) / 5, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, ?_⟩
          · rw [if_pos hsub]
            exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
          · omega
        · exfalso; exact hne (if_neg heq)
      · intro j hj hne
        by_cases heq : (75 : ℤ) * j ^ 2 - 25 * j = ((d - 2 : ℕ) : ℤ)
        · have h5j : (3 : ℤ) * (1 - 5 * j) ^ 2 - (1 - 5 * j) = (d : ℤ) := by
            push_cast [hd2] at heq; linarith
          have hp : (-1 : ℚ) ^ (1 - 5 * j).natAbs = -((-1 : ℚ) ^ j.natAbs) := by
            have hpar : ∃ t : ℕ, (1 - 5 * j).natAbs + j.natAbs = 2 * t + 1 := by
              by_cases hj0 : j ≤ 0
              · exact ⟨3 * j.natAbs, by omega⟩
              · exact ⟨3 * j.natAbs - 1, by omega⟩
            rcases hpar with ⟨t, ht⟩
            have hmul : (-1 : ℚ) ^ (1 - 5 * j).natAbs * (-1 : ℚ) ^ j.natAbs = -1 := by
              rw [← pow_add, ht, pow_add, pow_mul]; norm_num
            have hsq : (-1 : ℚ) ^ j.natAbs * (-1 : ℚ) ^ j.natAbs = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            calc (-1 : ℚ) ^ (1 - 5 * j).natAbs
                = (-1 : ℚ) ^ (1 - 5 * j).natAbs * ((-1 : ℚ) ^ j.natAbs * (-1 : ℚ) ^ j.natAbs) := by
                  rw [hsq, mul_one]
              _ = ((-1 : ℚ) ^ (1 - 5 * j).natAbs * (-1 : ℚ) ^ j.natAbs) * (-1 : ℚ) ^ j.natAbs := by ring
              _ = -((-1 : ℚ) ^ j.natAbs) := by rw [hmul]; ring
          rw [if_pos heq, if_pos h5j, hp]
        · exfalso; apply hne; rw [if_neg heq, neg_zero]
    · rw [if_neg hmod2]
      have hz : ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
          (if (75 : ℤ) * j ^ 2 - 25 * j = ((d - 2 : ℕ) : ℤ) then (-1 : ℚ) ^ j.natAbs else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases heq : (75 : ℤ) * j ^ 2 - 25 * j = ((d - 2 : ℕ) : ℤ)
        · exfalso
          have hpar : (75 * j ^ 2 - 25 * j) % 2 = 0 := by
            have hj2 : j % 2 = 0 ∨ j % 2 = 1 := by omega
            have hm : (75 * j ^ 2 - 25 * j) % 2 = (75 * (j % 2) ^ 2 - 25 * (j % 2)) % 2 := by
              have : j ^ 2 % 2 = (j % 2) ^ 2 % 2 := by simp [sq, Int.mul_emod]
              omega
            rw [hm]
            rcases hj2 with h | h <;> rw [h] <;> norm_num
          have h5 : (5 * (15 * j ^ 2 - 5 * j)) = ((d - 2 : ℕ) : ℤ) := by linarith
          have hmod5 : (5 * (15 * j ^ 2 - 5 * j)) % 5 = 0 := by omega
          omega
        · rw [if_neg heq]
      rw [hz, neg_zero]
  · rw [if_neg hd2, neg_zero]
    have hmod2 : d % 10 ≠ 2 := by omega
    rw [if_neg hmod2]

private lemma one_sub_mul_one_add {a b : ℕ} (hb : b = 2 * a) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ a) * (1 + (PowerSeries.X : PowerSeries ℚ) ^ a) =
      1 - (PowerSeries.X : PowerSeries ℚ) ^ b := by
  subst hb
  rw [two_mul, pow_add]
  ring

private lemma prod_range_two_mul_split (M : ℕ) (g : ℕ → PowerSeries ℚ) :
    ∏ m ∈ Finset.range (2 * M), g m =
      (∏ m ∈ Finset.range M, g (2 * m)) * ∏ m ∈ Finset.range M, g (2 * m + 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (2 * M)) (fun m => m % 2 = 0)]
  congr 1
  · refine Finset.prod_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      exact ⟨2 * m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
      congr 1; omega
  · refine Finset.prod_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
    · intro m1 hm1 m2 hm2 heq; simp only [Finset.mem_filter, Finset.mem_range] at hm1 hm2; omega
    · intro m hm; simp only [Finset.mem_range] at hm
      exact ⟨2 * m + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm
      congr 1; omega

private lemma qpi_prod_50_10 (M : ℕ) :
    Aprod 10 M * (jtpProdSgn 1 25 15 M * jtpProdSgn (-1) 50 20 M) =
      fProd 50 M * fProd 100 M * Bprod 10 (2 * M) := by
  unfold Aprod jtpProdSgn fProd Bprod
  have h1 : ∏ m ∈ Finset.range M,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (10 * (5 * m + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (10 * (5 * m + 4)))) =
      ∏ m ∈ Finset.Icc 1 M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m - 40)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m - 10))) := by
    refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · intro m1 _ m2 _ heq; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      have e1 : 10 * (5 * m + 1) = 50 * (m + 1) - 40 := by omega
      have e4 : 10 * (5 * m + 4) = 50 * (m + 1) - 10 := by omega
      rw [e1, e4]
  rw [h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hL : (∏ m ∈ Finset.Icc 1 M,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m - 40)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m - 10)) *
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * 25 * m)) *
          (1 + PowerSeries.C 1 * (PowerSeries.X : PowerSeries ℚ) ^ (2 * 25 * m - 25 - 15)) *
          (1 + PowerSeries.C 1 * (PowerSeries.X : PowerSeries ℚ) ^ (2 * 25 * m - 25 + 15)) *
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * 50 * m)) *
          (1 + PowerSeries.C (-1) * (PowerSeries.X : PowerSeries ℚ) ^ (2 * 50 * m - 50 - 20)) *
          (1 + PowerSeries.C (-1) * (PowerSeries.X : PowerSeries ℚ) ^ (2 * 50 * m - 50 + 20)))))) =
      (∏ m ∈ Finset.Icc 1 M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m)))) *
      ∏ m ∈ Finset.Icc 1 M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 80)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 70)) *
          ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 30)) *
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 20)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have a1 : 2 * 25 * m = 50 * m := by ring
    have a2 : 2 * 25 * m - 25 - 15 = 50 * m - 40 := by omega
    have a3 : 2 * 25 * m - 25 + 15 = 50 * m - 10 := by omega
    have b1 : 2 * 50 * m = 100 * m := by ring
    have b2 : 2 * 50 * m - 50 - 20 = 100 * m - 70 := by omega
    have b3 : 2 * 50 * m - 50 + 20 = 100 * m - 30 := by omega
    have hsq1 := one_sub_mul_one_add (a := 50 * m - 40) (b := 100 * m - 80) (by omega)
    have hsq2 := one_sub_mul_one_add (a := 50 * m - 10) (b := 100 * m - 20) (by omega)
    rw [a3, a2, a1, b3, b2, b1]
    simp only [map_one, one_mul, map_neg]
    set x40 : PowerSeries ℚ := 1 - PowerSeries.X ^ (50 * m - 40)
    set y40 : PowerSeries ℚ := 1 + PowerSeries.X ^ (50 * m - 40)
    set x10 : PowerSeries ℚ := 1 - PowerSeries.X ^ (50 * m - 10)
    set y10 : PowerSeries ℚ := 1 + PowerSeries.X ^ (50 * m - 10)
    set z50 : PowerSeries ℚ := 1 - PowerSeries.X ^ (50 * m)
    set z100 : PowerSeries ℚ := 1 - PowerSeries.X ^ (100 * m)
    set z70 : PowerSeries ℚ := 1 - PowerSeries.X ^ (100 * m - 70)
    set z30 : PowerSeries ℚ := 1 - PowerSeries.X ^ (100 * m - 30)
    have hsub70 : (1 : PowerSeries ℚ) + -1 * PowerSeries.X ^ (100 * m - 70) = z70 := by
      dsimp only [z70]; ring
    have hsub30 : (1 : PowerSeries ℚ) + -1 * PowerSeries.X ^ (100 * m - 30) = z30 := by
      dsimp only [z30]; ring
    rw [hsub70, hsub30]
    calc x40 * x10 * (z50 * y40 * y10 * (z100 * z70 * z30))
        = (z50 * z100) * ((x40 * y40) * z70 * (z30 * (x10 * y10))) := by ring
      _ = _ := by rw [hsq1, hsq2]
  rw [hL, Finset.prod_mul_distrib]
  congr 1
  have hB : (∏ m ∈ Finset.range (2 * M),
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (10 * (5 * m + 2))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (10 * (5 * m + 3))))) =
      ∏ m ∈ Finset.Icc 1 M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 80)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 70)) *
          ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 30)) *
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 20)))) := by
    rw [prod_range_two_mul_split M, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · intro m1 _ m2 _ heq; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      have e1 : 10 * (5 * (2 * m) + 2) = 100 * (m + 1) - 80 := by omega
      have e2 : 10 * (5 * (2 * m) + 3) = 100 * (m + 1) - 70 := by omega
      have e3 : 10 * (5 * (2 * m + 1) + 2) = 100 * (m + 1) - 30 := by omega
      have e4 : 10 * (5 * (2 * m + 1) + 3) = 100 * (m + 1) - 20 := by omega
      rw [e1, e2, e3, e4]
  exact hB.symm

private lemma qpi_prod_50_20 (M : ℕ) :
    Bprod 10 M * (jtpProdSgn 1 25 5 M * jtpProdSgn (-1) 50 40 M) =
      fProd 50 M * fProd 100 M * Aprod 10 (2 * M) := by
  unfold Bprod jtpProdSgn fProd Aprod
  have h1 : ∏ m ∈ Finset.range M,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (10 * (5 * m + 2))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (10 * (5 * m + 3)))) =
      ∏ m ∈ Finset.Icc 1 M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m - 30)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m - 20))) := by
    refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · intro m1 _ m2 _ heq; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      have e2 : 10 * (5 * m + 2) = 50 * (m + 1) - 30 := by omega
      have e3 : 10 * (5 * m + 3) = 50 * (m + 1) - 20 := by omega
      rw [e2, e3]
  rw [h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hL : (∏ m ∈ Finset.Icc 1 M,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m - 30)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m - 20)) *
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * 25 * m)) *
          (1 + PowerSeries.C 1 * (PowerSeries.X : PowerSeries ℚ) ^ (2 * 25 * m - 25 - 5)) *
          (1 + PowerSeries.C 1 * (PowerSeries.X : PowerSeries ℚ) ^ (2 * 25 * m - 25 + 5)) *
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * 50 * m)) *
          (1 + PowerSeries.C (-1) * (PowerSeries.X : PowerSeries ℚ) ^ (2 * 50 * m - 50 - 40)) *
          (1 + PowerSeries.C (-1) * (PowerSeries.X : PowerSeries ℚ) ^ (2 * 50 * m - 50 + 40)))))) =
      (∏ m ∈ Finset.Icc 1 M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (50 * m)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m)))) *
      ∏ m ∈ Finset.Icc 1 M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 90)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 60)) *
          ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 40)) *
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 10)))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm => ?_
    have hm1 := (Finset.mem_Icc.mp hm).1
    have a1 : 2 * 25 * m = 50 * m := by ring
    have a2 : 2 * 25 * m - 25 - 5 = 50 * m - 30 := by omega
    have a3 : 2 * 25 * m - 25 + 5 = 50 * m - 20 := by omega
    have b1 : 2 * 50 * m = 100 * m := by ring
    have b2 : 2 * 50 * m - 50 - 40 = 100 * m - 90 := by omega
    have b3 : 2 * 50 * m - 50 + 40 = 100 * m - 10 := by omega
    have hsq1 := one_sub_mul_one_add (a := 50 * m - 30) (b := 100 * m - 60) (by omega)
    have hsq2 := one_sub_mul_one_add (a := 50 * m - 20) (b := 100 * m - 40) (by omega)
    rw [a3, a2, a1, b3, b2, b1]
    simp only [map_one, one_mul, map_neg]
    set x30 : PowerSeries ℚ := 1 - PowerSeries.X ^ (50 * m - 30)
    set y30 : PowerSeries ℚ := 1 + PowerSeries.X ^ (50 * m - 30)
    set x20 : PowerSeries ℚ := 1 - PowerSeries.X ^ (50 * m - 20)
    set y20 : PowerSeries ℚ := 1 + PowerSeries.X ^ (50 * m - 20)
    set z50 : PowerSeries ℚ := 1 - PowerSeries.X ^ (50 * m)
    set z100 : PowerSeries ℚ := 1 - PowerSeries.X ^ (100 * m)
    set z90 : PowerSeries ℚ := 1 - PowerSeries.X ^ (100 * m - 90)
    set z10 : PowerSeries ℚ := 1 - PowerSeries.X ^ (100 * m - 10)
    have hsub90 : (1 : PowerSeries ℚ) + -1 * PowerSeries.X ^ (100 * m - 90) = z90 := by
      dsimp only [z90]; ring
    have hsub10 : (1 : PowerSeries ℚ) + -1 * PowerSeries.X ^ (100 * m - 10) = z10 := by
      dsimp only [z10]; ring
    rw [hsub90, hsub10]
    calc x30 * x20 * (z50 * y30 * y20 * (z100 * z90 * z10))
        = (z50 * z100) * (z90 * (x30 * y30) * ((x20 * y20) * z10)) := by ring
      _ = _ := by rw [hsq1, hsq2]
  rw [hL, Finset.prod_mul_distrib]
  congr 1
  have hA : (∏ m ∈ Finset.range (2 * M),
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (10 * (5 * m + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (10 * (5 * m + 4))))) =
      ∏ m ∈ Finset.Icc 1 M,
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 90)) *
          (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 60)) *
          ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 40)) *
            (1 - (PowerSeries.X : PowerSeries ℚ) ^ (100 * m - 10)))) := by
    rw [prod_range_two_mul_split M, ← Finset.prod_mul_distrib]
    refine Finset.prod_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · intro m1 _ m2 _ heq; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      have e1 : 10 * (5 * (2 * m) + 1) = 100 * (m + 1) - 90 := by omega
      have e2 : 10 * (5 * (2 * m) + 4) = 100 * (m + 1) - 60 := by omega
      have e3 : 10 * (5 * (2 * m + 1) + 1) = 100 * (m + 1) - 40 := by omega
      have e4 : 10 * (5 * (2 * m + 1) + 4) = 100 * (m + 1) - 10 := by omega
      rw [e1, e2, e3, e4]
  exact hA.symm

-- Part 3B: QPI sum identity and Watson 5-dissection of fProd 2

private lemma qpi_expA_ge {b : ℕ} (hb : b = 10 ∨ b = 20) (m : ℤ) :
    m ^ 2 ≤ 25 * m * (m - 1) + (b : ℤ) * m := by
  rcases hb with rfl | rfl <;>
  · push_cast
    by_cases hm : m = 0
    · subst hm; simp
    · have h1 : (1 : ℤ) ≤ m.natAbs := by omega
      have h2 : (m.natAbs : ℤ) ^ 2 = m ^ 2 := Int.natAbs_sq m
      have : 1 ≤ m ^ 2 := by nlinarith
      have : m ≤ m ^ 2 := by nlinarith
      have : -m ≤ m ^ 2 := by nlinarith
      nlinarith

private lemma qpi_expB_ge {b : ℕ} (hb : b = 10 ∨ b = 20) (r : ℤ) :
    r ^ 2 ≤ 50 * r ^ 2 + 2 * (b : ℤ) * r := by
  rcases hb with rfl | rfl <;>
  · push_cast
    by_cases hr : r = 0
    · subst hr; simp
    · have h1 : (1 : ℤ) ≤ r.natAbs := by omega
      have h2 : (r.natAbs : ℤ) ^ 2 = r ^ 2 := Int.natAbs_sq r
      have : r ≤ r ^ 2 := by nlinarith
      have : -r ≤ r ^ 2 := by nlinarith
      nlinarith

private lemma qpi_e1_ge {b : ℕ} (hb : b = 10 ∨ b = 20) (j : ℤ) :
    j ^ 2 ≤ 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j := by
  rcases hb with rfl | rfl <;>
  · push_cast
    by_cases hj : j = 0
    · subst hj; simp
    · have h1 : (1 : ℤ) ≤ j.natAbs := by omega
      have h2 : (j.natAbs : ℤ) ^ 2 = j ^ 2 := Int.natAbs_sq j
      have : j ≤ j ^ 2 := by nlinarith
      have : -j ≤ j ^ 2 := by nlinarith
      nlinarith

private lemma qpi_e2_ge {b : ℕ} (hb : b = 10 ∨ b = 20) (j : ℤ) :
    j ^ 2 ≤ 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) := by
  rcases hb with rfl | rfl <;>
  · push_cast
    by_cases hj : j = 0
    · subst hj; norm_num
    · have h1 : (1 : ℤ) ≤ j.natAbs := by omega
      have h2 : (j.natAbs : ℤ) ^ 2 = j ^ 2 := Int.natAbs_sq j
      have : j ≤ j ^ 2 := by nlinarith
      have : -j ≤ j ^ 2 := by nlinarith
      nlinarith

private lemma qpi_s_ge (s : ℤ) : s ^ 2 ≤ 50 * (3 * s ^ 2 + s) := by
  by_cases hs : s = 0
  · subst hs; simp
  · have h1 : (1 : ℤ) ≤ s.natAbs := by omega
    have h2 : (s.natAbs : ℤ) ^ 2 = s ^ 2 := Int.natAbs_sq s
    have : s ≤ s ^ 2 := by nlinarith
    have : -s ≤ s ^ 2 := by nlinarith
    nlinarith

private lemma neg_one_pow_natAbs_mul (a b : ℤ) :
    (-1 : ℚ) ^ a.natAbs * (-1 : ℚ) ^ b.natAbs = (-1 : ℚ) ^ (a + b).natAbs := by
  have hpar : ∃ t : ℕ, a.natAbs + b.natAbs = (a + b).natAbs + 2 * t := by
    by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;> by_cases hab : 0 ≤ a + b
    · exact ⟨0, by omega⟩
    · exfalso; omega
    · exact ⟨b.natAbs, by omega⟩
    · exact ⟨a.natAbs, by omega⟩
    · exact ⟨a.natAbs, by omega⟩
    · exact ⟨b.natAbs, by omega⟩
    · exfalso; omega
    · exact ⟨0, by omega⟩
  rcases hpar with ⟨t, ht⟩
  rw [← pow_add, ht, pow_add, pow_mul]
  norm_num

private noncomputable def qpiSumSer (b M : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d =>
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M,
      ((if (25 : ℤ) * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j = (d : ℤ) then (-1 : ℚ) ^ j.natAbs else 0) +
       (if (25 : ℤ) * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) = (d : ℤ) then (-1 : ℚ) ^ j.natAbs else 0))

private lemma qpi_var_bound {N d : ℕ} {x E1 E2 : ℤ} (hd : d ≤ N)
    (h1 : x ^ 2 ≤ E1) (h2 : 0 ≤ E2) (hsum : E1 + E2 = (d : ℤ)) :
    x.natAbs ≤ N := by
  by_cases hle : x.natAbs ≤ N
  · exact hle
  · exfalso
    have hsq1 : (x.natAbs : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
    have hN1 : (N + 1 : ℤ) ≤ (x.natAbs : ℤ) := by omega
    have hsq : (N + 1 : ℤ) ≤ x ^ 2 := by nlinarith
    omega

private lemma neg_one_pow_cancel_odd {a b : ℕ} (h : ∃ t : ℕ, a + b = 2 * t + 1) :
    (-1 : ℚ) ^ a + (-1 : ℚ) ^ b = 0 := by
  rcases h with ⟨t, ht⟩
  have hmul : (-1 : ℚ) ^ a * (-1 : ℚ) ^ b = -1 := by
    rw [← pow_add, ht, pow_add, pow_mul]; norm_num
  have hsq : (-1 : ℚ) ^ b * (-1 : ℚ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℚ) ^ a + (-1 : ℚ) ^ b
      = (-1 : ℚ) ^ a * ((-1 : ℚ) ^ b * (-1 : ℚ) ^ b) + (-1 : ℚ) ^ b := by rw [hsq, mul_one]
    _ = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ b) * (-1 : ℚ) ^ b + (-1 : ℚ) ^ b := by ring
    _ = 0 := by rw [hmul]; ring

private lemma neg_one_pow_eq_even_sum {a b : ℕ} (h : ∃ t : ℕ, a + b = 2 * t) :
    (-1 : ℚ) ^ a = (-1 : ℚ) ^ b := by
  rcases h with ⟨t, ht⟩
  have hmul : (-1 : ℚ) ^ a * (-1 : ℚ) ^ b = 1 := by
    rw [← pow_add, ht, pow_mul]; norm_num
  have hsq : (-1 : ℚ) ^ b * (-1 : ℚ) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℚ) ^ a
      = (-1 : ℚ) ^ a * ((-1 : ℚ) ^ b * (-1 : ℚ) ^ b) := by rw [hsq, mul_one]
    _ = ((-1 : ℚ) ^ a * (-1 : ℚ) ^ b) * (-1 : ℚ) ^ b := by ring
    _ = (-1 : ℚ) ^ b := by rw [hmul, one_mul]

private def qpiROf (k s : ℤ) : ℤ :=
  if k % 3 = 2 then k / 3 + 1 + s else k / 3 + s

private def qpiMOf (k s : ℤ) : ℤ :=
  k - 2 * qpiROf k s

private lemma qpi_lhs_expand {b d N M : ℕ} (hb : b = 10 ∨ b = 20)
    (hM : 10 * N + 20 ≤ M) (hd : d ≤ N) :
    PowerSeries.coeff d (jtpProdSgn 1 25 (25 - b) M * jtpProdSgn (-1) 50 (2 * b) M) =
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      if 25 * m * (m - 1) + (b : ℤ) * m + (50 * r ^ 2 + 2 * (b : ℤ) * r) = (d : ℤ)
      then (-1 : ℚ) ^ r.natAbs else 0 := by
  have h2M : 2 * N + 2 ≤ M := by omega
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun e f => PowerSeries.coeff e (jtpProdSgn 1 25 (25 - b) M) *
      PowerSeries.coeff f (jtpProdSgn (-1) 50 (2 * b) M))]
  have hterm : ∀ e ∈ Finset.range (d + 1),
      PowerSeries.coeff e (jtpProdSgn 1 25 (25 - b) M) *
        PowerSeries.coeff (d - e) (jtpProdSgn (-1) 50 (2 * b) M) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
        (if 25 * m * (m - 1) + (b : ℤ) * m = (e : ℤ) then (1 : ℚ) else 0) *
          (if 50 * r ^ 2 + 2 * (b : ℤ) * r = ((d - e : ℕ) : ℤ) then (-1 : ℚ) ^ r.natAbs else 0) := by
    intro e he
    have he' : e ≤ N := by have := Finset.mem_range.mp he; omega
    have hde' : d - e ≤ N := by omega
    rw [jtp_coeff_sgn (Or.inl rfl) (by omega) (by omega) h2M he',
      jtp_coeff_sgn (Or.inr rfl) (by omega) (by omega) h2M hde']
    have hJA : (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        if ((25 : ℕ) : ℤ) * k ^ 2 + ((25 - b : ℕ) : ℤ) * k = (e : ℤ) then (1 : ℚ) ^ k.natAbs else 0) =
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          if 25 * m * (m - 1) + (b : ℤ) * m = (e : ℤ) then 1 else 0 := by
      refine Finset.sum_bij (fun k _ => -k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k1 _ k2 _ h; omega
      · intro m hm; exact ⟨-m, by simp only [Finset.mem_Icc] at hm ⊢; omega, by omega⟩
      · intro k _
        have h1 : ((25 : ℕ) : ℤ) * k ^ 2 + ((25 - b : ℕ) : ℤ) * k =
            25 * (-k) * ((-k) - 1) + (b : ℤ) * (-k) := by
          have hb25 : b ≤ 25 := by omega
          push_cast [hb25]; ring
        simp only [h1, one_pow]
    rw [hJA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h2b : ((2 * b : ℕ) : ℤ) = 2 * (b : ℤ) := by push_cast; ring
    rw [h2b]
    simp only [Nat.cast_ofNat]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hm0 := le_trans (sq_nonneg m) (qpi_expA_ge hb m)
  have hr0 := le_trans (sq_nonneg r) (qpi_expB_ge hb r)
  by_cases hsum : 25 * m * (m - 1) + (b : ℤ) * m + (50 * r ^ 2 + 2 * (b : ℤ) * r) = (d : ℤ)
  · rw [if_pos hsum]
    have hed : (25 * m * (m - 1) + (b : ℤ) * m).toNat ∈ Finset.range (d + 1) :=
      Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single (25 * m * (m - 1) + (b : ℤ) * m).toNat]
    · have he1 : 25 * m * (m - 1) + (b : ℤ) * m =
          ((25 * m * (m - 1) + (b : ℤ) * m).toNat : ℤ) := by omega
      have he2 : 50 * r ^ 2 + 2 * (b : ℤ) * r =
          ((d - (25 * m * (m - 1) + (b : ℤ) * m).toNat : ℕ) : ℤ) := by omega
      rw [if_pos he1, if_pos he2, one_mul]
    · intro e _ hne
      have : 25 * m * (m - 1) + (b : ℤ) * m ≠ (e : ℤ) := by omega
      rw [if_neg this, zero_mul]
    · intro hnot; exfalso; exact hnot hed
  · rw [if_neg hsum]
    refine Finset.sum_eq_zero fun e he => ?_
    by_cases he1 : 25 * m * (m - 1) + (b : ℤ) * m = (e : ℤ)
    · have he' : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      have he2 : 50 * r ^ 2 + 2 * (b : ℤ) * r ≠ ((d - e : ℕ) : ℤ) := by
        push_cast [he']; omega
      rw [if_neg he2, mul_zero]
    · rw [if_neg he1, zero_mul]

private lemma qpi_rhs_expand {b d N M : ℕ} (hb : b = 10 ∨ b = 20)
    (hM : 10 * N + 20 ≤ M) (hd : d ≤ N) :
    PowerSeries.coeff d (fProd 100 (3 * M) * qpiSumSer b M) =
    (∑ j ∈ Finset.Icc (-(M : ℤ)) M, ∑ s ∈ Finset.Icc (-(M : ℤ)) M,
      if 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j + 50 * (3 * s ^ 2 + s) = (d : ℤ)
      then (-1 : ℚ) ^ (j + s).natAbs else 0) +
    (∑ j ∈ Finset.Icc (-(M : ℤ)) M, ∑ s ∈ Finset.Icc (-(M : ℤ)) M,
      if 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) + 50 * (3 * s ^ 2 + s) = (d : ℤ)
      then (-1 : ℚ) ^ (j + s).natAbs else 0) := by
  have h2M : 2 * N + 2 ≤ M := by omega
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun e f => PowerSeries.coeff e (fProd 100 (3 * M)) *
      PowerSeries.coeff f (qpiSumSer b M))]
  have hterm : ∀ e ∈ Finset.range (d + 1),
      PowerSeries.coeff e (fProd 100 (3 * M)) *
        PowerSeries.coeff (d - e) (qpiSumSer b M) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ∑ s ∈ Finset.Icc (-(M : ℤ)) M,
        (if 50 * (3 * s ^ 2 + s) = (e : ℤ) then (-1 : ℚ) ^ s.natAbs else 0) *
          ((if 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j = ((d - e : ℕ) : ℤ)
            then (-1 : ℚ) ^ j.natAbs else 0) +
           (if 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) = ((d - e : ℕ) : ℤ)
            then (-1 : ℚ) ^ j.natAbs else 0)) := by
    intro e he
    have he' : e ≤ N := by have := Finset.mem_range.mp he; omega
    rw [coeff_fProd_euler (s := 50) (by omega) h2M he']
    have hF : (∑ s ∈ Finset.Icc (-(M : ℤ)) M,
        if 3 * ((50 : ℕ) : ℤ) * s ^ 2 - ((50 : ℕ) : ℤ) * s = (e : ℤ)
        then (-1 : ℚ) ^ s.natAbs else 0) =
        ∑ s ∈ Finset.Icc (-(M : ℤ)) M,
          if 50 * (3 * s ^ 2 + s) = (e : ℤ) then (-1 : ℚ) ^ s.natAbs else 0 := by
      refine Finset.sum_bij (fun s _ => -s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
      · intro s1 _ s2 _ h; omega
      · intro s hs; exact ⟨-s, by simp only [Finset.mem_Icc] at hs ⊢; omega, by omega⟩
      · intro s _
        have h2 : 3 * ((50 : ℕ) : ℤ) * s ^ 2 - ((50 : ℕ) : ℤ) * s = 50 * (3 * (-s) ^ 2 + (-s)) := by
          push_cast; ring
        simp only [h2, Int.natAbs_neg]
    rw [hF, qpiSumSer, PowerSeries.coeff_mk, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hmain :
      (∑ j ∈ Finset.Icc (-(M : ℤ)) M, ∑ e ∈ Finset.range (d + 1), ∑ s ∈ Finset.Icc (-(M : ℤ)) M,
          (if 50 * (3 * s ^ 2 + s) = (e : ℤ) then (-1 : ℚ) ^ s.natAbs else 0) *
            ((if 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j = ((d - e : ℕ) : ℤ)
              then (-1 : ℚ) ^ j.natAbs else 0) +
             (if 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) = ((d - e : ℕ) : ℤ)
              then (-1 : ℚ) ^ j.natAbs else 0))) =
      ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ∑ s ∈ Finset.Icc (-(M : ℤ)) M,
        ((if 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j + 50 * (3 * s ^ 2 + s) = (d : ℤ)
          then (-1 : ℚ) ^ (j + s).natAbs else 0) +
         (if 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) + 50 * (3 * s ^ 2 + s) = (d : ℤ)
          then (-1 : ℚ) ^ (j + s).natAbs else 0)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs0 := le_trans (sq_nonneg s) (qpi_s_ge s)
    have he10 := le_trans (sq_nonneg j) (qpi_e1_ge hb j)
    have he20 := le_trans (sq_nonneg j) (qpi_e2_ge hb j)
    have hsplit_sum :
        (∑ e ∈ Finset.range (d + 1),
          (if 50 * (3 * s ^ 2 + s) = (e : ℤ) then (-1 : ℚ) ^ s.natAbs else 0) *
            ((if 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j = ((d - e : ℕ) : ℤ)
              then (-1 : ℚ) ^ j.natAbs else 0) +
             (if 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) = ((d - e : ℕ) : ℤ)
              then (-1 : ℚ) ^ j.natAbs else 0))) =
        (∑ e ∈ Finset.range (d + 1),
          (if 50 * (3 * s ^ 2 + s) = (e : ℤ) then (-1 : ℚ) ^ s.natAbs else 0) *
            (if 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j = ((d - e : ℕ) : ℤ)
              then (-1 : ℚ) ^ j.natAbs else 0)) +
        (∑ e ∈ Finset.range (d + 1),
          (if 50 * (3 * s ^ 2 + s) = (e : ℤ) then (-1 : ℚ) ^ s.natAbs else 0) *
            (if 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) = ((d - e : ℕ) : ℤ)
              then (-1 : ℚ) ^ j.natAbs else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hsplit_sum]
    congr 1
    · by_cases hsum : 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j + 50 * (3 * s ^ 2 + s) = (d : ℤ)
      · rw [if_pos hsum]
        have hed : (50 * (3 * s ^ 2 + s)).toNat ∈ Finset.range (d + 1) :=
          Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (50 * (3 * s ^ 2 + s)).toNat]
        · have hs1 : 50 * (3 * s ^ 2 + s) = ((50 * (3 * s ^ 2 + s)).toNat : ℤ) := by omega
          have hs2 : 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j =
              ((d - (50 * (3 * s ^ 2 + s)).toNat : ℕ) : ℤ) := by omega
          rw [if_pos hs1, if_pos hs2, mul_comm, neg_one_pow_natAbs_mul]
        · intro e _ hne
          have : 50 * (3 * s ^ 2 + s) ≠ (e : ℤ) := by omega
          rw [if_neg this, zero_mul]
        · intro hnot; exfalso; exact hnot hed
      · rw [if_neg hsum]
        refine Finset.sum_eq_zero fun e he => ?_
        by_cases he' : 50 * (3 * s ^ 2 + s) = (e : ℤ)
        · have hed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
          have hne : 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j ≠ ((d - e : ℕ) : ℤ) := by
            push_cast [hed]; omega
          rw [if_neg hne, mul_zero]
        · rw [if_neg he', zero_mul]
    · by_cases hsum : 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) + 50 * (3 * s ^ 2 + s) = (d : ℤ)
      · rw [if_pos hsum]
        have hed : (50 * (3 * s ^ 2 + s)).toNat ∈ Finset.range (d + 1) :=
          Finset.mem_range.mpr (by omega)
        rw [Finset.sum_eq_single (50 * (3 * s ^ 2 + s)).toNat]
        · have hs1 : 50 * (3 * s ^ 2 + s) = ((50 * (3 * s ^ 2 + s)).toNat : ℤ) := by omega
          have hs2 : 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) =
              ((d - (50 * (3 * s ^ 2 + s)).toNat : ℕ) : ℤ) := by omega
          rw [if_pos hs1, if_pos hs2, mul_comm, neg_one_pow_natAbs_mul]
        · intro e _ hne
          have : 50 * (3 * s ^ 2 + s) ≠ (e : ℤ) := by omega
          rw [if_neg this, zero_mul]
        · intro hnot; exfalso; exact hnot hed
      · rw [if_neg hsum]
        refine Finset.sum_eq_zero fun e he => ?_
        by_cases he' : 50 * (3 * s ^ 2 + s) = (e : ℤ)
        · have hed : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
          have hne : 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) ≠ ((d - e : ℕ) : ℤ) := by
            push_cast [hed]; omega
          rw [if_neg hne, mul_zero]
        · rw [if_neg he', zero_mul]
  rw [hmain, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_add_distrib

private lemma qpi_lhs_reindex {b d N M : ℕ} (hb : b = 10 ∨ b = 20)
    (hM : 10 * N + 20 ≤ M) (hd : d ≤ N) :
    (∑ m ∈ Finset.Icc (-(M : ℤ)) M, ∑ r ∈ Finset.Icc (-(M : ℤ)) M,
      if 25 * m * (m - 1) + (b : ℤ) * m + (50 * r ^ 2 + 2 * (b : ℤ) * r) = (d : ℤ)
      then (-1 : ℚ) ^ r.natAbs else 0) =
    ∑ k ∈ Finset.Icc (-(3 * ((N : ℤ) + 2) + 2)) (3 * ((N : ℤ) + 2) + 2),
      ∑ s ∈ Finset.Icc (-(2 * ((N : ℤ) + 2) + 2) - 1) (2 * ((N : ℤ) + 2) + 2),
        if 25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
        then (-1 : ℚ) ^ (qpiROf k s).natAbs else 0 := by
  set R0 : ℤ := (N : ℤ) + 2
  set K0 : ℤ := 3 * R0 + 2
  set S0 : ℤ := 2 * R0 + 2
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine (Finset.sum_bij_ne_zero (fun p _ _ => (p.1 - 2 * qpiROf p.1 p.2, qpiROf p.1 p.2))
    ?_ ?_ ?_ ?_).symm
  · intro p hp _
    have hp' := Finset.mem_product.mp hp
    have hk := Finset.mem_Icc.mp hp'.1
    have hs := Finset.mem_Icc.mp hp'.2
    dsimp only [qpiROf]
    split_ifs <;> exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro p1 _ _ p2 _ _ heq
    have h1 : p1.1 - 2 * qpiROf p1.1 p1.2 = p2.1 - 2 * qpiROf p2.1 p2.2 := congrArg Prod.fst heq
    have h2 : qpiROf p1.1 p1.2 = qpiROf p2.1 p2.2 := congrArg Prod.snd heq
    have hk : p1.1 = p2.1 := by omega
    have hs : p1.2 = p2.2 := by
      dsimp only [qpiROf] at h2
      rw [hk] at h2
      split_ifs at h2 <;> omega
    exact Prod.ext hk hs
  · intro p hp hne
    by_cases heq : 25 * p.1 * (p.1 - 1) + (b : ℤ) * p.1 + (50 * p.2 ^ 2 + 2 * (b : ℤ) * p.2) = (d : ℤ)
    · have hm_bnd := qpi_var_bound hd (qpi_expA_ge hb p.1) (le_trans (sq_nonneg p.2) (qpi_expB_ge hb p.2)) heq
      have hr_bnd := qpi_var_bound hd (qpi_expB_ge hb p.2) (le_trans (sq_nonneg p.1) (qpi_expA_ge hb p.1))
        (by linarith)
      set k : ℤ := p.1 + 2 * p.2
      set s : ℤ := if k % 3 = 2 then p.2 - (k / 3 + 1) else p.2 - k / 3
      have hk_mem : k ∈ Finset.Icc (-K0) K0 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hs_mem : s ∈ Finset.Icc (-S0 - 1) S0 := by
        simp only [Finset.mem_Icc, s]
        split_ifs <;> omega
      have hr_eq : qpiROf k s = p.2 := by
        dsimp only [qpiROf, s]; split_ifs <;> omega
      have hm_eq : qpiMOf k s = p.1 := by
        dsimp only [qpiMOf]; rw [hr_eq]; omega
      refine ⟨(k, s), Finset.mem_product.mpr ⟨hk_mem, hs_mem⟩, ?_, ?_⟩
      · dsimp only
        rw [hm_eq, hr_eq, if_pos heq]
        exact pow_ne_zero _ (by norm_num)
      · exact Prod.ext hm_eq hr_eq
    · exfalso; exact hne (if_neg heq)
  · intro p _ _; rfl

private lemma qpi_mod2_zero (b d : ℕ) (K0 S0 : ℤ) :
    (∑ k ∈ (Finset.Icc (-K0) K0).filter (fun k => k % 3 = 2), ∑ s ∈ Finset.Icc (-S0 - 1) S0,
      if 25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
          (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
      then (-1 : ℚ) ^ (qpiROf k s).natAbs else 0) = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk2 : k % 3 = 2 := (Finset.mem_filter.mp hk).2
  set q : ℤ := k / 3
  have hkj : k = 3 * q + 2 := by omega
  refine Finset.sum_involution (fun s _ => -1 - s) ?_ ?_ ?_ ?_
  · intro s _
    have hr1 : qpiROf k s = q + 1 + s := by dsimp only [qpiROf]; rw [if_pos hk2]
    have hr2 : qpiROf k (-1 - s) = q + 1 + (-1 - s) := by dsimp only [qpiROf]; rw [if_pos hk2]
    have hm1 : qpiMOf k s = q - 2 * s := by dsimp only [qpiMOf]; rw [hr1, hkj]; ring
    have hm2 : qpiMOf k (-1 - s) = q - 2 * (-1 - s) := by dsimp only [qpiMOf]; rw [hr2, hkj]; ring
    have hexp_eq :
        25 * (qpiMOf k (-1 - s)) * (qpiMOf k (-1 - s) - 1) + (b : ℤ) * (qpiMOf k (-1 - s)) +
            (50 * (qpiROf k (-1 - s)) ^ 2 + 2 * (b : ℤ) * (qpiROf k (-1 - s))) =
        25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) := by
      rw [hr1, hr2, hm1, hm2]; ring
    rw [hexp_eq]
    by_cases heq :
        25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
    · rw [if_pos heq, if_pos heq]
      refine neg_one_pow_cancel_odd ?_
      rw [hr1, hr2]
      by_cases h1 : 0 ≤ q + 1 + (-1 - s) <;> by_cases h2 : 0 ≤ q + 1 + s
      · exact ⟨q.natAbs, by omega⟩
      · exact ⟨(-s - 1).natAbs, by omega⟩
      · exact ⟨s.natAbs, by omega⟩
      · exact ⟨(-q - 1).natAbs, by omega⟩
    · rw [if_neg heq, if_neg heq, add_zero]
  · intro s _ _; omega
  · intro s hs; simp only [Finset.mem_Icc] at hs ⊢; omega
  · intro s _; omega

private lemma qpi_mod0_match {b d N M : ℕ} (hb : b = 10 ∨ b = 20)
    (hM : 10 * N + 20 ≤ M) (hd : d ≤ N) :
    (∑ k ∈ (Finset.Icc (-(3 * ((N : ℤ) + 2) + 2)) (3 * ((N : ℤ) + 2) + 2)).filter (fun k => k % 3 = 0),
      ∑ s ∈ Finset.Icc (-(2 * ((N : ℤ) + 2) + 2) - 1) (2 * ((N : ℤ) + 2) + 2),
        if 25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
        then (-1 : ℚ) ^ (qpiROf k s).natAbs else 0) =
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ∑ s ∈ Finset.Icc (-(M : ℤ)) M,
      if 25 * (3 * j ^ 2 - j) + 3 * (b : ℤ) * j + 50 * (3 * s ^ 2 + s) = (d : ℤ)
      then (-1 : ℚ) ^ (j + s).natAbs else 0 := by
  set R0 : ℤ := (N : ℤ) + 2
  set K0 : ℤ := 3 * R0 + 2
  set S0 : ℤ := 2 * R0 + 2
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1 / 3, p.2)) ?_ ?_ ?_ ?_
  · intro p hp _
    have hp' := Finset.mem_product.mp hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp'
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro p1 hp1 _ p2 hp2 _ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    have hf := congrArg Prod.fst heq
    have hs := congrArg Prod.snd heq
    exact Prod.ext (by omega) hs
  · intro p hp hne
    by_cases heq : 25 * (3 * p.1 ^ 2 - p.1) + 3 * (b : ℤ) * p.1 + 50 * (3 * p.2 ^ 2 + p.2) = (d : ℤ)
    · have hj_bnd := qpi_var_bound hd (qpi_e1_ge hb p.1) (le_trans (sq_nonneg p.2) (qpi_s_ge p.2)) heq
      have hs_bnd := qpi_var_bound hd (qpi_s_ge p.2) (le_trans (sq_nonneg p.1) (qpi_e1_ge hb p.1))
        (by linarith)
      refine ⟨(3 * p.1, p.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
      · have hk0 : (3 * p.1) % 3 = 0 := by omega
        have hr_eq : qpiROf (3 * p.1) p.2 = p.1 + p.2 := by
          dsimp only [qpiROf]; rw [if_neg (by omega)]; omega
        have hm_eq : qpiMOf (3 * p.1) p.2 = p.1 - 2 * p.2 := by
          dsimp only [qpiMOf]; rw [hr_eq]; ring
        have hexp : 25 * (qpiMOf (3 * p.1) p.2) * (qpiMOf (3 * p.1) p.2 - 1) +
            (b : ℤ) * (qpiMOf (3 * p.1) p.2) +
            (50 * (qpiROf (3 * p.1) p.2) ^ 2 + 2 * (b : ℤ) * (qpiROf (3 * p.1) p.2)) = (d : ℤ) := by
          rw [hm_eq, hr_eq]; linarith
        rw [if_pos hexp]
        exact pow_ne_zero _ (by norm_num)
      · exact Prod.ext (by omega) rfl
    · exfalso; exact hne (if_neg heq)
  · intro p hp _
    have hk0 : p.1 % 3 = 0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hr_eq : qpiROf p.1 p.2 = p.1 / 3 + p.2 := by
      dsimp only [qpiROf]; rw [if_neg (by omega)]
    have hm_eq : qpiMOf p.1 p.2 = p.1 / 3 - 2 * p.2 := by
      dsimp only [qpiMOf]; rw [hr_eq]; omega
    have hexp :
        25 * (qpiMOf p.1 p.2) * (qpiMOf p.1 p.2 - 1) + (b : ℤ) * (qpiMOf p.1 p.2) +
            (50 * (qpiROf p.1 p.2) ^ 2 + 2 * (b : ℤ) * (qpiROf p.1 p.2)) =
        25 * (3 * (p.1 / 3) ^ 2 - (p.1 / 3)) + 3 * (b : ℤ) * (p.1 / 3) +
            50 * (3 * p.2 ^ 2 + p.2) := by
      rw [hm_eq, hr_eq]; ring
    rw [hexp, hr_eq]

private lemma qpi_mod1_match {b d N M : ℕ} (hb : b = 10 ∨ b = 20)
    (hM : 10 * N + 20 ≤ M) (hd : d ≤ N) :
    (∑ k ∈ (Finset.Icc (-(3 * ((N : ℤ) + 2) + 2)) (3 * ((N : ℤ) + 2) + 2)).filter (fun k => k % 3 = 1),
      ∑ s ∈ Finset.Icc (-(2 * ((N : ℤ) + 2) + 2) - 1) (2 * ((N : ℤ) + 2) + 2),
        if 25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
        then (-1 : ℚ) ^ (qpiROf k s).natAbs else 0) =
    ∑ j ∈ Finset.Icc (-(M : ℤ)) M, ∑ s ∈ Finset.Icc (-(M : ℤ)) M,
      if 25 * (3 * j ^ 2 + j) + (3 * j + 1) * (b : ℤ) + 50 * (3 * s ^ 2 + s) = (d : ℤ)
      then (-1 : ℚ) ^ (j + s).natAbs else 0 := by
  set R0 : ℤ := (N : ℤ) + 2
  set K0 : ℤ := 3 * R0 + 2
  set S0 : ℤ := 2 * R0 + 2
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1 / 3, -p.2)) ?_ ?_ ?_ ?_
  · intro p hp _
    have hp' := Finset.mem_product.mp hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp'
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  · intro p1 hp1 _ p2 hp2 _ heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
    have hf := congrArg Prod.fst heq
    have hs := congrArg Prod.snd heq
    exact Prod.ext (by omega) (by omega)
  · intro p hp hne
    by_cases heq : 25 * (3 * p.1 ^ 2 + p.1) + (3 * p.1 + 1) * (b : ℤ) + 50 * (3 * p.2 ^ 2 + p.2) = (d : ℤ)
    · have hj_bnd := qpi_var_bound hd (qpi_e2_ge hb p.1) (le_trans (sq_nonneg p.2) (qpi_s_ge p.2)) heq
      have hs_bnd := qpi_var_bound hd (qpi_s_ge p.2) (le_trans (sq_nonneg p.1) (qpi_e2_ge hb p.1))
        (by linarith)
      refine ⟨(3 * p.1 + 1, -p.2), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩, ?_, ?_⟩
      · have hk1 : (3 * p.1 + 1) % 3 = 1 := by omega
        have hr_eq : qpiROf (3 * p.1 + 1) (-p.2) = p.1 - p.2 := by
          dsimp only [qpiROf]; rw [if_neg (by omega)]; omega
        have hm_eq : qpiMOf (3 * p.1 + 1) (-p.2) = p.1 + 1 + 2 * p.2 := by
          dsimp only [qpiMOf]; rw [hr_eq]; omega
        have hexp : 25 * (qpiMOf (3 * p.1 + 1) (-p.2)) * (qpiMOf (3 * p.1 + 1) (-p.2) - 1) +
            (b : ℤ) * (qpiMOf (3 * p.1 + 1) (-p.2)) +
            (50 * (qpiROf (3 * p.1 + 1) (-p.2)) ^ 2 + 2 * (b : ℤ) * (qpiROf (3 * p.1 + 1) (-p.2))) =
            (d : ℤ) := by
          rw [hm_eq, hr_eq]; linarith
        rw [if_pos hexp]
        exact pow_ne_zero _ (by norm_num)
      · exact Prod.ext (by omega) (by omega)
    · exfalso; exact hne (if_neg heq)
  · intro p hp _
    have hk1 : p.1 % 3 = 1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hr_eq : qpiROf p.1 p.2 = p.1 / 3 + p.2 := by
      dsimp only [qpiROf]; rw [if_neg (by omega)]
    have hm_eq : qpiMOf p.1 p.2 = p.1 / 3 + 1 - 2 * p.2 := by
      dsimp only [qpiMOf]; rw [hr_eq]; omega
    have hexp :
        25 * (qpiMOf p.1 p.2) * (qpiMOf p.1 p.2 - 1) + (b : ℤ) * (qpiMOf p.1 p.2) +
            (50 * (qpiROf p.1 p.2) ^ 2 + 2 * (b : ℤ) * (qpiROf p.1 p.2)) =
        25 * (3 * (p.1 / 3) ^ 2 + (p.1 / 3)) + (3 * (p.1 / 3) + 1) * (b : ℤ) +
            50 * (3 * (-p.2) ^ 2 + (-p.2)) := by
      rw [hm_eq, hr_eq]; ring
    rw [hexp, hr_eq, show p.1 / 3 + (-p.2) = p.1 / 3 - p.2 by ring]
    dsimp only
    congr 1
    refine neg_one_pow_eq_even_sum ?_
    by_cases h1 : 0 ≤ p.1 / 3 + p.2 <;> by_cases h2 : 0 ≤ p.1 / 3 - p.2
    · exact ⟨(p.1 / 3).natAbs, by omega⟩
    · exact ⟨p.2.natAbs, by omega⟩
    · exact ⟨(-p.2).natAbs, by omega⟩
    · exact ⟨(-(p.1 / 3)).natAbs, by omega⟩

private lemma agree_qpi_sum {b N M : ℕ} (hb : b = 10 ∨ b = 20) (hM : 10 * N + 20 ≤ M) :
    AgreeUpTo N (jtpProdSgn 1 25 (25 - b) M * jtpProdSgn (-1) 50 (2 * b) M)
      (fProd 100 (3 * M) * qpiSumSer b M) := by
  intro d hd
  rw [qpi_lhs_expand hb hM hd, qpi_rhs_expand hb hM hd, qpi_lhs_reindex hb hM hd]
  set R0 : ℤ := (N : ℤ) + 2
  set K0 : ℤ := 3 * R0 + 2
  set S0 : ℤ := 2 * R0 + 2
  have hKsplit :
      (∑ k ∈ Finset.Icc (-K0) K0, ∑ s ∈ Finset.Icc (-S0 - 1) S0,
        if 25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
        then (-1 : ℚ) ^ (qpiROf k s).natAbs else 0) =
      (∑ k ∈ (Finset.Icc (-K0) K0).filter (fun k => k % 3 = 0), ∑ s ∈ Finset.Icc (-S0 - 1) S0,
        if 25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
        then (-1 : ℚ) ^ (qpiROf k s).natAbs else 0) +
      (∑ k ∈ (Finset.Icc (-K0) K0).filter (fun k => k % 3 = 1), ∑ s ∈ Finset.Icc (-S0 - 1) S0,
        if 25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
        then (-1 : ℚ) ^ (qpiROf k s).natAbs else 0) +
      (∑ k ∈ (Finset.Icc (-K0) K0).filter (fun k => k % 3 = 2), ∑ s ∈ Finset.Icc (-S0 - 1) S0,
        if 25 * (qpiMOf k s) * (qpiMOf k s - 1) + (b : ℤ) * (qpiMOf k s) +
            (50 * (qpiROf k s) ^ 2 + 2 * (b : ℤ) * (qpiROf k s)) = (d : ℤ)
        then (-1 : ℚ) ^ (qpiROf k s).natAbs else 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-K0) K0) (fun k => k % 3 = 2),
      add_comm]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc (-K0) K0).filter (fun k => ¬ k % 3 = 2))
      (fun k => k % 3 = 0)]
    congr 1
    · rw [Finset.filter_filter]
      refine Finset.sum_congr (by ext k; simp; omega) fun _ _ => rfl
    · rw [Finset.filter_filter]
      refine Finset.sum_congr (by ext k; simp; omega) fun _ _ => rfl
  rw [hKsplit, qpi_mod2_zero, add_zero, qpi_mod0_match hb hM hd, qpi_mod1_match hb hM hd]

-- Part 3C: Monotonicity, PowerSeries substitution, and Watson 5-dissection

private lemma agree_prod_one {α R : Type*} [CommSemiring R] {N : ℕ} (t : Finset α)
    (f : α → PowerSeries R) (hf : ∀ a ∈ t, AgreeUpTo N (f a) 1) :
    AgreeUpTo N (∏ a ∈ t, f a) 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [agree_refl]
  | insert a u ha ih =>
    rw [Finset.prod_insert ha]
    have ha' := hf a (Finset.mem_insert_self a u)
    have hu' := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa using agree_mul ha' hu'

private lemma agree_fProd_mono {s M1 M2 N : ℕ} (hs : 0 < s) (hM1 : N + 1 ≤ M1) (hM2 : M1 ≤ M2) :
    AgreeUpTo N (fProd s M1) (fProd s M2) := by
  have hsplit : Finset.Icc 1 M2 = Finset.Icc 1 M1 ∪ Finset.Icc (M1 + 1) M2 := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M1) (Finset.Icc (M1 + 1) M2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  unfold fProd
  rw [hsplit, Finset.prod_union hdisj]
  have hhi : AgreeUpTo N (∏ m ∈ Finset.Icc (M1 + 1) M2, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * m))) 1 :=
    agree_prod_one _ _ fun m hm => by
      have hm1 : M1 + 1 ≤ m := (Finset.mem_Icc.mp hm).1
      exact agree_one_sub_X_pow (by nlinarith)
  simpa using agree_symm (agree_mul (agree_refl _) hhi)

private lemma agree_Aprod_mono {s M1 M2 N : ℕ} (hs : 0 < s) (hM1 : N + 1 ≤ M1) (hM2 : M1 ≤ M2) :
    AgreeUpTo N (Aprod s M1) (Aprod s M2) := by
  have hsplit : Finset.range M2 = Finset.range M1 ∪ Finset.Ico M1 M2 := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range M1) (Finset.Ico M1 M2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  unfold Aprod
  rw [hsplit, Finset.prod_union hdisj]
  have hhi : AgreeUpTo N (∏ n ∈ Finset.Ico M1 M2,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * n + 1))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * n + 4))))) 1 :=
    agree_prod_one _ _ fun n hn => by
      have hn1 : M1 ≤ n := (Finset.mem_Ico.mp hn).1
      simpa using agree_mul
        (agree_one_sub_X_pow (R := ℚ) (d := s * (5 * n + 1)) (by nlinarith))
        (agree_one_sub_X_pow (R := ℚ) (d := s * (5 * n + 4)) (by nlinarith))
  simpa using agree_symm (agree_mul (agree_refl _) hhi)

private lemma agree_Bprod_mono {s M1 M2 N : ℕ} (hs : 0 < s) (hM1 : N + 1 ≤ M1) (hM2 : M1 ≤ M2) :
    AgreeUpTo N (Bprod s M1) (Bprod s M2) := by
  have hsplit : Finset.range M2 = Finset.range M1 ∪ Finset.Ico M1 M2 := by
    ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range M1) (Finset.Ico M1 M2) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  unfold Bprod
  rw [hsplit, Finset.prod_union hdisj]
  have hhi : AgreeUpTo N (∏ n ∈ Finset.Ico M1 M2,
      ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * n + 2))) *
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (5 * n + 3))))) 1 :=
    agree_prod_one _ _ fun n hn => by
      have hn1 : M1 ≤ n := (Finset.mem_Ico.mp hn).1
      simpa using agree_mul
        (agree_one_sub_X_pow (R := ℚ) (d := s * (5 * n + 2)) (by nlinarith))
        (agree_one_sub_X_pow (R := ℚ) (d := s * (5 * n + 3)) (by nlinarith))
  simpa using agree_symm (agree_mul (agree_refl _) hhi)

private noncomputable def substPowFun {R : Type*} [Semiring R] (k : ℕ) (F : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun d => if k ∣ d then PowerSeries.coeff (d / k) F else 0

private lemma substPowFun_coeff {R : Type*} [Semiring R] (k d : ℕ) (F : PowerSeries R) :
    PowerSeries.coeff d (substPowFun k F) = if k ∣ d then PowerSeries.coeff (d / k) F else 0 := by
  simp [substPowFun]

private lemma substPowFun_one {R : Type*} [Semiring R] {k : ℕ} :
    substPowFun k (1 : PowerSeries R) = 1 := by
  ext d
  rw [substPowFun_coeff, PowerSeries.coeff_one, PowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0; simp
  · by_cases hdvd : k ∣ d
    · have hdk : d / k ≠ 0 := by
        intro h0
        have := Nat.div_mul_cancel hdvd
        rw [h0, zero_mul] at this
        exact hd0 this.symm
      simp [hd0, hdvd, hdk]
    · simp [hd0, hdvd]

private lemma substPowFun_mul {R : Type*} [Semiring R] {k : ℕ} (hk : 0 < k) (F G : PowerSeries R) :
    substPowFun k (F * G) = substPowFun k F * substPowFun k G := by
  ext d
  rw [substPowFun_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a F * PowerSeries.coeff b G),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (substPowFun k F) * PowerSeries.coeff b (substPowFun k G))]
  by_cases hdvd : k ∣ d
  · rw [if_pos hdvd]
    have hsplit : (∑ e ∈ Finset.range (d + 1),
        PowerSeries.coeff e (substPowFun k F) * PowerSeries.coeff (d - e) (substPowFun k G)) =
        ∑ e ∈ (Finset.range (d + 1)).filter (fun e => k ∣ e),
          PowerSeries.coeff e (substPowFun k F) * PowerSeries.coeff (d - e) (substPowFun k G) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (d + 1)) (fun e => k ∣ e)]
      have hzero : (∑ e ∈ (Finset.range (d + 1)).filter (fun e => ¬ k ∣ e),
          PowerSeries.coeff e (substPowFun k F) * PowerSeries.coeff (d - e) (substPowFun k G)) = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        have hnot := (Finset.mem_filter.mp he).2
        rw [substPowFun_coeff, if_neg hnot, zero_mul]
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun e _ => e * k) ?_ ?_ ?_ ?_
    · intro e he
      have hle : e ≤ d / k := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
      have hmul_le : e * k ≤ d := by
        calc e * k ≤ (d / k) * k := Nat.mul_le_mul_right k hle
          _ = d := Nat.div_mul_cancel hdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmul_le), dvd_mul_left k e⟩
    · intro e1 _ e2 _ heq
      exact Nat.mul_right_cancel hk heq
    · intro e he
      have he' := Finset.mem_filter.mp he
      have helt : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he'.1)
      have hedvd := he'.2
      refine ⟨e / k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right helt)),
        Nat.div_mul_cancel hedvd⟩
    · intro e he
      have hdsub : k ∣ d - e * k :=
        ⟨d / k - e, by rw [Nat.mul_sub_left_distrib, mul_comm k (d / k), Nat.div_mul_cancel hdvd,
          mul_comm k e]⟩
      have hdiv : (d - e * k) / k = d / k - e := by
        have h1 : (d - e * k) / k * k = (d / k - e) * k := by
          rw [Nat.div_mul_cancel hdsub, Nat.sub_mul, Nat.div_mul_cancel hdvd]
        exact Nat.mul_right_cancel hk h1
      rw [substPowFun_coeff, substPowFun_coeff, if_pos (dvd_mul_left k e), if_pos hdsub,
        Nat.mul_div_cancel _ hk, hdiv]
  · rw [if_neg hdvd]
    symm
    refine Finset.sum_eq_zero fun e he => ?_
    have hle : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
    rw [substPowFun_coeff, substPowFun_coeff]
    by_cases he1 : k ∣ e
    · have he2 : ¬ k ∣ d - e := by
        intro he2
        apply hdvd
        rw [← Nat.add_sub_of_le hle]
        exact Nat.dvd_add he1 he2
      simp [he2]
    · simp [he1]

private noncomputable def substPow {R : Type*} [Semiring R] {k : ℕ} (hk : 0 < k) :
    PowerSeries R →+* PowerSeries R where
  toFun := substPowFun k
  map_one' := substPowFun_one
  map_zero' := by ext d; simp [substPowFun_coeff]
  map_mul' := substPowFun_mul hk
  map_add' := fun F G => by
    ext d
    simp only [map_add, substPowFun_coeff]
    split_ifs <;> simp

private lemma substPow_coeff {R : Type*} [Semiring R] {k : ℕ} (hk : 0 < k) (d : ℕ)
    (F : PowerSeries R) :
    PowerSeries.coeff d (substPow hk F) = if k ∣ d then PowerSeries.coeff (d / k) F else 0 := by
  simp [substPow, substPowFun]

private lemma substPow_X {R : Type*} [Semiring R] {k : ℕ} (hk : 0 < k) :
    substPow hk (PowerSeries.X : PowerSeries R) = PowerSeries.X ^ k := by
  ext d
  rw [substPow_coeff, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  by_cases hdk : d = k
  · subst hdk; simp [Nat.div_self hk]
  · by_cases hdvd : k ∣ d
    · have hne : d / k ≠ 1 := by
        intro h1
        have := Nat.div_mul_cancel hdvd
        rw [h1, one_mul] at this
        exact hdk this.symm
      simp [hdk, hdvd, hne]
    · simp [hdk, hdvd]

private lemma substPow_X_pow {R : Type*} [Semiring R] {k : ℕ} (hk : 0 < k) (m : ℕ) :
    substPow hk ((PowerSeries.X : PowerSeries R) ^ m) = PowerSeries.X ^ (k * m) := by
  rw [map_pow, substPow_X hk, ← pow_mul]

private lemma substPow_geo {k : ℕ} (hk : 0 < k) (m : ℕ) :
    substPow hk (geo m) = geo (k * m) := by
  ext d
  rw [substPow_coeff]
  simp only [geo, PowerSeries.coeff_mk]
  by_cases hk_dvd : k ∣ d
  · rw [if_pos hk_dvd]
    by_cases hm_dvd : m ∣ d / k
    · have hkm : k * m ∣ d := by
        rcases hm_dvd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc d = (d / k) * k := (Nat.div_mul_cancel hk_dvd).symm
          _ = (m * t) * k := by rw [ht]
          _ = k * m * t := by ring
      simp [hkm, hm_dvd]
    · have hkm : ¬ (k * m ∣ d) := by
        intro ⟨t, ht⟩
        apply hm_dvd
        refine ⟨t, ?_⟩
        have : (d / k) * k = (m * t) * k := by
          rw [Nat.div_mul_cancel hk_dvd, ht]; ring
        exact Nat.mul_right_cancel hk this
      simp [hkm, hm_dvd]
  · rw [if_neg hk_dvd]
    have hkm : ¬ (k * m ∣ d) := fun h => hk_dvd (dvd_trans (dvd_mul_right k m) h)
    simp [hkm]

private lemma agree_substPow {R : Type*} [Semiring R] {k N : ℕ} (hk : 0 < k)
    {F G : PowerSeries R} (h : AgreeUpTo N F G) :
    AgreeUpTo (k * N) (substPow hk F) (substPow hk G) := by
  intro d hd
  rw [substPow_coeff, substPow_coeff]
  split_ifs with hdvd
  · exact h (d / k) (Nat.div_le_of_le_mul hd)
  · rfl

private lemma substPow_i2q {k : ℕ} (hk : 0 < k) (F : PowerSeries ℤ) :
    substPow hk (i2q F) = i2q (substPow hk F) := by
  ext d
  rw [substPow_coeff, i2q_coeff, i2q_coeff, substPow_coeff]
  split_ifs <;> simp

private lemma substPow_fProd {k s M : ℕ} (hk : 0 < k) :
    substPow hk (fProd s M) = fProd (k * s) M := by
  unfold fProd
  rw [map_prod]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_sub, map_one, substPow_X_pow hk, mul_assoc]

private lemma substPow_R {k s M : ℕ} (hk : 0 < k) :
    substPow hk (R s M) = R (k * s) M := by
  unfold R
  rw [map_prod]
  refine Finset.prod_congr rfl fun n _ => ?_
  simp only [map_mul, map_sub, map_one, substPow_X_pow hk, substPow_geo hk, ← mul_assoc]

private lemma substPow_phiNeg {k s M : ℕ} (hk : 0 < k) :
    substPow hk (phiNeg s M) = phiNeg (k * s) M := by
  unfold phiNeg
  rw [map_add, map_one, map_mul, map_ofNat, map_sum]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_pow, map_neg, map_one, substPow_X_pow hk, ← mul_assoc]

private lemma eq_neg_of_add_eq_zero {a b : ℚ} (h : a + b = 0) : a = -b := by linarith

private lemma three_sq_sub_even (j : ℤ) : (3 * j ^ 2 - j) % 2 = 0 := by
  rcases Int.emod_two_eq_zero_or_one j with h | h
  · have : (3 * j ^ 2 - j) % 2 = (3 * (j % 2) ^ 2 - j % 2) % 2 := by
      have : j ^ 2 % 2 = (j % 2) ^ 2 % 2 := by simp [sq, Int.mul_emod]
      omega
    rw [this, h]; norm_num
  · have : (3 * j ^ 2 - j) % 2 = (3 * (j % 2) ^ 2 - j % 2) % 2 := by
      have : j ^ 2 % 2 = (j % 2) ^ 2 % 2 := by simp [sq, Int.mul_emod]
      omega
    rw [this, h]; norm_num

private lemma three_sq_add_even (j : ℤ) : (3 * j ^ 2 + j) % 2 = 0 := by
  have := three_sq_sub_even j
  omega

private lemma agree_qpiSumSer_eulerP0 {N M : ℕ} (hM : 2 * N + 2 ≤ M) :
    AgreeUpTo N (qpiSumSer 10 M) (eulerP 0 M) := by
  intro d hd
  rw [qpiSumSer, eulerP, PowerSeries.coeff_mk, PowerSeries.coeff_mk, Finset.sum_add_distrib]
  by_cases hd10 : d % 10 = 0
  · rw [if_pos hd10]
    have hsplit :
        (∑ k ∈ Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ)),
          if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) =
        (∑ k ∈ (Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).filter (fun k => k % 5 = 0),
          if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) +
        (∑ k ∈ (Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).filter (fun k => k % 5 = 2),
          if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ)))
        (fun k => k % 5 = 0)]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).filter (fun k => ¬ k % 5 = 0))
        (fun k => k % 5 = 2)]
      have hrest : (∑ k ∈ ((Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).filter
          (fun k => ¬ k % 5 = 0)).filter (fun k => ¬ k % 5 = 2),
          if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk0 : k % 5 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
        have hk2 : k % 5 ≠ 2 := (Finset.mem_filter.mp hk).2
        rw [if_neg]
        intro heq
        have hd5 : (3 * k ^ 2 - k) % 5 = 0 := by omega
        have hk5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
        have hm : (3 * k ^ 2 - k) % 5 = (3 * (k % 5) ^ 2 - k % 5) % 5 := by
          have : k ^ 2 % 5 = (k % 5) ^ 2 % 5 := by simp [sq, Int.mul_emod]
          omega
        rw [hm] at hd5
        rcases hk5 with h | h | h | h | h <;> rw [h] at hd5 <;> simp_all
      rw [hrest, add_zero, Finset.filter_filter]
      refine Finset.sum_congr (by ext k; simp; omega) fun _ _ => rfl
    rw [hsplit]
    congr 1
    · symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => -k / 5) ?_ ?_ ?_ ?_
      · intro k hk _
        have hk' := Finset.mem_filter.mp hk
        have hkI := Finset.mem_Icc.mp hk'.1
        have hk5 := hk'.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k1 hk1 _ k2 hk2 _ heq
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2
        omega
      · intro j hj hne
        by_cases heq : 25 * (3 * j ^ 2 - j) + 3 * ((10 : ℕ) : ℤ) * j = (d : ℤ)
        · have hj_bnd := qpi_var_bound hd (qpi_e1_ge (Or.inl rfl) j) (le_refl 0)
            (by push_cast at heq ⊢; linarith)
          refine ⟨-5 * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
            ?_, by omega⟩
          have h3k : (3 : ℤ) * (-5 * j) ^ 2 - (-5 * j) = (d : ℤ) := by
            push_cast at heq; linarith
          rw [if_pos h3k]
          exact pow_ne_zero _ (by norm_num)
        · exfalso; exact hne (if_neg heq)
      · intro k hk _
        have hk5 : k % 5 = 0 := (Finset.mem_filter.mp hk).2
        have hk_eq : k = -5 * (-k / 5) := by omega
        have hexp : 25 * (3 * (-k / 5) ^ 2 - (-k / 5)) + 3 * ((10 : ℕ) : ℤ) * (-k / 5) =
            (3 : ℤ) * k ^ 2 - k := by
          conv_rhs => rw [hk_eq]
          push_cast; ring
        rw [hexp]
        congr 1
        refine neg_one_pow_eq_even_sum ?_
        set j : ℤ := -k / 5
        have hkj : k = -5 * j := hk_eq
        rw [hkj]
        by_cases h1 : 0 ≤ j
        · exact ⟨(3 * j).natAbs, by omega⟩
        · exact ⟨(-3 * j).natAbs, by omega⟩
    · symm
      refine Finset.sum_bij_ne_zero (fun k _ _ => (k - 2) / 5) ?_ ?_ ?_ ?_
      · intro k hk _
        have hk' := Finset.mem_filter.mp hk
        have hkI := Finset.mem_Icc.mp hk'.1
        have hk5 := hk'.2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k1 hk1 _ k2 hk2 _ heq
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2
        omega
      · intro j hj hne
        by_cases heq : 25 * (3 * j ^ 2 + j) + (3 * j + 1) * ((10 : ℕ) : ℤ) = (d : ℤ)
        · have hj_bnd := qpi_var_bound hd (qpi_e2_ge (Or.inl rfl) j) (le_refl 0)
            (by push_cast at heq ⊢; linarith)
          refine ⟨5 * j + 2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
            ?_, by omega⟩
          have h3k : (3 : ℤ) * (5 * j + 2) ^ 2 - (5 * j + 2) = (d : ℤ) := by
            push_cast at heq; linarith
          rw [if_pos h3k]
          exact pow_ne_zero _ (by norm_num)
        · exfalso; exact hne (if_neg heq)
      · intro k hk _
        have hk5 : k % 5 = 2 := (Finset.mem_filter.mp hk).2
        have hk_eq : k = 5 * ((k - 2) / 5) + 2 := by omega
        have hexp : 25 * (3 * ((k - 2) / 5) ^ 2 + (k - 2) / 5) +
            (3 * ((k - 2) / 5) + 1) * ((10 : ℕ) : ℤ) = (3 : ℤ) * k ^ 2 - k := by
          conv_rhs => rw [hk_eq]
          push_cast; ring
        rw [hexp]
        congr 1
        refine neg_one_pow_eq_even_sum ?_
        by_cases h1 : 0 ≤ (k - 2) / 5 <;> by_cases h2 : 0 ≤ k
        · exact ⟨(3 * ((k - 2) / 5) + 1).natAbs, by omega⟩
        · exact ⟨(2 * ((k - 2) / 5) + 1).natAbs, by omega⟩
        · exact ⟨(2 * ((k - 2) / 5) + 1).natAbs, by omega⟩
        · exact ⟨(-3 * ((k - 2) / 5) - 1).natAbs, by omega⟩
  · rw [if_neg hd10]
    have h1 : (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
        if (25 : ℤ) * (3 * j ^ 2 - j) + 3 * ((10 : ℕ) : ℤ) * j = (d : ℤ)
        then (-1 : ℚ) ^ j.natAbs else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro heq
      have h2 := three_sq_sub_even j
      push_cast at heq
      omega
    have h2 : (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
        if (25 : ℤ) * (3 * j ^ 2 + j) + (3 * j + 1) * ((10 : ℕ) : ℤ) = (d : ℤ)
        then (-1 : ℚ) ^ j.natAbs else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro heq
      have h2' := three_sq_add_even j
      push_cast at heq
      omega
    rw [h1, h2, add_zero]

private lemma agree_qpiSumSer_eulerP4 {N M : ℕ} (hM : 2 * N + 2 ≤ M) :
    AgreeUpTo N ((PowerSeries.X : PowerSeries ℚ) ^ 4 * qpiSumSer 20 M) (-eulerP 4 M) := by
  intro d hd
  rw [map_neg, PowerSeries.coeff_X_pow_mul', eulerP, PowerSeries.coeff_mk]
  by_cases hd4 : 4 ≤ d
  · rw [if_pos hd4, qpiSumSer, PowerSeries.coeff_mk, Finset.sum_add_distrib]
    by_cases hd10 : d % 10 = 4
    · rw [if_pos hd10]
      have hsplit :
          (∑ k ∈ Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ)),
            if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) =
          (∑ k ∈ (Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).filter (fun k => k % 5 = 4),
            if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) +
          (∑ k ∈ (Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).filter (fun k => k % 5 = 3),
            if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ)))
          (fun k => k % 5 = 4)]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not
          ((Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).filter (fun k => ¬ k % 5 = 4))
          (fun k => k % 5 = 3)]
        have hrest : (∑ k ∈ ((Finset.Icc (-(3 * (M : ℤ))) (3 * (M : ℤ))).filter
            (fun k => ¬ k % 5 = 4)).filter (fun k => ¬ k % 5 = 3),
            if (3 : ℤ) * k ^ 2 - k = (d : ℤ) then (-1 : ℚ) ^ k.natAbs else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          have hk4 : k % 5 ≠ 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          have hk3 : k % 5 ≠ 3 := (Finset.mem_filter.mp hk).2
          rw [if_neg]
          intro heq
          have hd5 : (3 * k ^ 2 - k) % 5 = 4 := by omega
          have hk5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
          have hm : (3 * k ^ 2 - k) % 5 = (3 * (k % 5) ^ 2 - k % 5) % 5 := by
            have : k ^ 2 % 5 = (k % 5) ^ 2 % 5 := by simp [sq, Int.mul_emod]
            omega
          rw [hm] at hd5
          rcases hk5 with h | h | h | h | h <;> rw [h] at hd5 <;> simp_all
        rw [hrest, add_zero, Finset.filter_filter]
        refine Finset.sum_congr (by ext k; simp; omega) fun _ _ => rfl
      rw [hsplit, neg_add]
      congr 1
      · rw [← Finset.sum_neg_distrib]
        symm
        refine Finset.sum_bij_ne_zero (fun k _ _ => (-k - 1) / 5) ?_ ?_ ?_ ?_
        · intro k hk _
          have hk' := Finset.mem_filter.mp hk
          have hkI := Finset.mem_Icc.mp hk'.1
          have hk5 := hk'.2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k1 hk1 _ k2 hk2 _ heq
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          omega
        · intro j hj hne
          by_cases heq : 25 * (3 * j ^ 2 - j) + 3 * ((20 : ℕ) : ℤ) * j = ((d - 4 : ℕ) : ℤ)
          · have hj_bnd := qpi_var_bound (by omega : d - 4 ≤ N) (qpi_e1_ge (Or.inr rfl) j) (le_refl 0)
              (by push_cast at heq ⊢; linarith)
            refine ⟨-5 * j - 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
              ?_, by omega⟩
            have h3k : (3 : ℤ) * (-5 * j - 1) ^ 2 - (-5 * j - 1) = (d : ℤ) := by
              push_cast [hd4] at heq; linarith
            rw [if_pos h3k, neg_ne_zero]
            exact pow_ne_zero _ (by norm_num)
          · exfalso; exact hne (if_neg heq)
        · intro k hk _
          have hk5 : k % 5 = 4 := (Finset.mem_filter.mp hk).2
          have hk_eq : k = -5 * ((-k - 1) / 5) - 1 := by omega
          have hexp : 25 * (3 * ((-k - 1) / 5) ^ 2 - (-k - 1) / 5) + 3 * ((20 : ℕ) : ℤ) * ((-k - 1) / 5) =
              ((d - 4 : ℕ) : ℤ) ↔ (3 : ℤ) * k ^ 2 - k = (d : ℤ) := by
            push_cast [hd4]
            have hpoly : 25 * (3 * ((-k - 1) / 5) ^ 2 - (-k - 1) / 5) + 3 * (20 : ℤ) * ((-k - 1) / 5) + 4 =
                (3 : ℤ) * k ^ 2 - k := by
              conv_rhs => rw [hk_eq]
              ring
            constructor <;> intro h <;> linarith
          by_cases h3k : (3 : ℤ) * k ^ 2 - k = (d : ℤ)
          · rw [if_pos (hexp.mpr h3k), if_pos h3k]
            symm
            refine eq_neg_of_add_eq_zero (neg_one_pow_cancel_odd ?_)
            set j : ℤ := (-k - 1) / 5
            have hkj : k = -5 * j - 1 := hk_eq
            rw [hkj]
            by_cases h1 : 0 ≤ j
            · exact ⟨(3 * j).natAbs, by omega⟩
            · exact ⟨(-3 * j - 1).natAbs, by omega⟩
          · rw [if_neg (mt hexp.mp h3k), if_neg h3k, neg_zero]
      · rw [← Finset.sum_neg_distrib]
        symm
        refine Finset.sum_bij_ne_zero (fun k _ _ => (k - 3) / 5) ?_ ?_ ?_ ?_
        · intro k hk _
          have hk' := Finset.mem_filter.mp hk
          have hkI := Finset.mem_Icc.mp hk'.1
          have hk5 := hk'.2
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro k1 hk1 _ k2 hk2 _ heq
          have h1 := (Finset.mem_filter.mp hk1).2
          have h2 := (Finset.mem_filter.mp hk2).2
          omega
        · intro j hj hne
          by_cases heq : 25 * (3 * j ^ 2 + j) + (3 * j + 1) * ((20 : ℕ) : ℤ) = ((d - 4 : ℕ) : ℤ)
          · have hj_bnd := qpi_var_bound (by omega : d - 4 ≤ N) (qpi_e2_ge (Or.inr rfl) j) (le_refl 0)
              (by push_cast at heq ⊢; linarith)
            refine ⟨5 * j + 3, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
              ?_, by omega⟩
            have h3k : (3 : ℤ) * (5 * j + 3) ^ 2 - (5 * j + 3) = (d : ℤ) := by
              push_cast [hd4] at heq; linarith
            rw [if_pos h3k, neg_ne_zero]
            exact pow_ne_zero _ (by norm_num)
          · exfalso; exact hne (if_neg heq)
        · intro k hk _
          have hk5 : k % 5 = 3 := (Finset.mem_filter.mp hk).2
          have hk_eq : k = 5 * ((k - 3) / 5) + 3 := by omega
          have hexp : 25 * (3 * ((k - 3) / 5) ^ 2 + (k - 3) / 5) + (3 * ((k - 3) / 5) + 1) * ((20 : ℕ) : ℤ) =
              ((d - 4 : ℕ) : ℤ) ↔ (3 : ℤ) * k ^ 2 - k = (d : ℤ) := by
            push_cast [hd4]
            have hpoly : 25 * (3 * ((k - 3) / 5) ^ 2 + (k - 3) / 5) + (3 * ((k - 3) / 5) + 1) * (20 : ℤ) + 4 =
                (3 : ℤ) * k ^ 2 - k := by
              conv_rhs => rw [hk_eq]
              ring
            constructor <;> intro h <;> linarith
          by_cases h3k : (3 : ℤ) * k ^ 2 - k = (d : ℤ)
          · rw [if_pos (hexp.mpr h3k), if_pos h3k]
            symm
            refine eq_neg_of_add_eq_zero (neg_one_pow_cancel_odd ?_)
            set j : ℤ := (k - 3) / 5
            have hkj : k = 5 * j + 3 := hk_eq
            rw [hkj]
            by_cases h1 : 0 ≤ j
            · exact ⟨(3 * j + 1).natAbs, by omega⟩
            · exact ⟨(-3 * j - 2).natAbs, by omega⟩
          · rw [if_neg (mt hexp.mp h3k), if_neg h3k, neg_zero]
    · rw [if_neg hd10, neg_zero]
      have h1 : (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
          if (25 : ℤ) * (3 * j ^ 2 - j) + 3 * ((20 : ℕ) : ℤ) * j = ((d - 4 : ℕ) : ℤ)
          then (-1 : ℚ) ^ j.natAbs else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        intro heq
        have h2 := three_sq_sub_even j
        push_cast [hd4] at heq
        omega
      have h2 : (∑ j ∈ Finset.Icc (-(M : ℤ)) M,
          if (25 : ℤ) * (3 * j ^ 2 + j) + (3 * j + 1) * ((20 : ℕ) : ℤ) = ((d - 4 : ℕ) : ℤ)
          then (-1 : ℚ) ^ j.natAbs else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [if_neg]
        intro heq
        have h2' := three_sq_add_even j
        push_cast [hd4] at heq
        omega
      rw [h1, h2, add_zero]
  · rw [if_neg hd4, if_neg (by omega), neg_zero]

private noncomputable def uSer (K : ℕ) : PowerSeries ℚ :=
  (PowerSeries.X : PowerSeries ℚ) ^ 2 * i2q (R 10 K)

private noncomputable def vSer (K : ℕ) : PowerSeries ℚ :=
  (PowerSeries.X : PowerSeries ℚ) ^ 4 * i2q (R 20 K)

private lemma substPow2_uSer (K : ℕ) :
    substPow (by omega : 0 < 2) (uSer K) = vSer K := by
  unfold uSer vSer
  rw [map_mul, substPow_X_pow (by omega : 0 < 2), substPow_i2q, substPow_R (by omega)]

private lemma agree_watson_fProd2 {N K : ℕ} (hK : N + 1 ≤ K) :
    AgreeUpTo N (fProd 2 K * Aprod 10 K * Bprod 10 K)
      (fProd 50 K * (Bprod 10 K ^ 2 - (PowerSeries.X : PowerSeries ℚ) ^ 2 * Aprod 10 K * Bprod 10 K -
        (PowerSeries.X : PowerSeries ℚ) ^ 4 * Aprod 10 K ^ 2)) := by
  set M : ℕ := 10 * N + 20 + K
  have hM : 10 * N + 20 ≤ M := by omega
  have h2M : 2 * N + 2 ≤ M := by omega
  have hKM : K ≤ M := by omega
  have hK2M : K ≤ 2 * M := by omega
  have hK3M : K ≤ 3 * M := by omega
  have hA10 : AgreeUpTo N (Aprod 10 K) (Aprod 10 M) := agree_Aprod_mono (by omega) hK hKM
  have hB10 : AgreeUpTo N (Bprod 10 K) (Bprod 10 M) := agree_Bprod_mono (by omega) hK hKM
  have hB10_2 : AgreeUpTo N (Bprod 10 (2 * M)) (Bprod 10 K) :=
    agree_symm (agree_Bprod_mono (by omega) hK hK2M)
  have hA10_2 : AgreeUpTo N (Aprod 10 (2 * M)) (Aprod 10 K) :=
    agree_symm (agree_Aprod_mono (by omega) hK hK2M)
  have hf50 : AgreeUpTo N (fProd 50 M) (fProd 50 K) :=
    agree_symm (agree_fProd_mono (by omega) hK hKM)
  have hf50_3 : AgreeUpTo N (fProd 50 (3 * M)) (fProd 50 K) :=
    agree_symm (agree_fProd_mono (by omega) hK hK3M)
  have hf100 : AgreeUpTo N (fProd 100 (3 * M)) (fProd 100 M) :=
    agree_symm (agree_fProd_mono (by norm_num : 0 < 100) (by omega) (by omega))
  have hf2 : AgreeUpTo N (fProd 2 K) (fProd 2 (3 * M)) :=
    agree_fProd_mono (by omega) hK hK3M
  have hu100 : PowerSeries.coeff 0 (fProd 100 M) ≠ 0 := by
    rw [coeff_zero_fProd _ _ (by omega)]; norm_num
  -- b = 10 -> Aprod 10 K * eulerP 0 M ≡ fProd 50 K * Bprod 10 K
  have hP0_pre : AgreeUpTo N (fProd 50 M * fProd 100 M * Bprod 10 (2 * M))
      (Aprod 10 M * (fProd 100 (3 * M) * qpiSumSer 10 M)) := by
    have hq := agree_mul_left (Aprod 10 M) (agree_qpi_sum (Or.inl rfl) hM)
    rwa [qpi_prod_50_10 M] at hq
  have hP0_mid : AgreeUpTo N (fProd 100 M * (fProd 50 K * Bprod 10 K))
      (fProd 100 M * (Aprod 10 K * eulerP 0 M)) := by
    have h1 := agree_mul (agree_mul hf50 (agree_refl (fProd 100 M))) hB10_2
    have h2 := agree_mul (agree_symm hA10)
      (agree_mul hf100 (agree_qpiSumSer_eulerP0 h2M))
    have h12 := agree_trans (agree_symm h1) (agree_trans hP0_pre h2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h12
  have hP0 : AgreeUpTo N (Aprod 10 K * eulerP 0 M) (fProd 50 K * Bprod 10 K) :=
    agree_symm (agree_cancel_unit hu100 hP0_mid)
  -- b = 20 -> Bprod 10 K * eulerP 4 M ≡ - X^4 * fProd 50 K * Aprod 10 K
  have hP4_pre : AgreeUpTo N ((PowerSeries.X : PowerSeries ℚ) ^ 4 * (fProd 50 M * fProd 100 M * Aprod 10 (2 * M)))
      (Bprod 10 M * (fProd 100 (3 * M) * ((PowerSeries.X : PowerSeries ℚ) ^ 4 * qpiSumSer 20 M))) := by
    have hq := agree_mul_left ((PowerSeries.X : PowerSeries ℚ) ^ 4 * Bprod 10 M)
      (agree_qpi_sum (Or.inr rfl) hM)
    have hL : (PowerSeries.X : PowerSeries ℚ) ^ 4 * Bprod 10 M *
        (jtpProdSgn 1 25 (25 - 20) M * jtpProdSgn (-1) 50 (2 * 20) M) =
        (PowerSeries.X : PowerSeries ℚ) ^ 4 * (fProd 50 M * fProd 100 M * Aprod 10 (2 * M)) := by
      have hprod := qpi_prod_50_20 M
      rw [mul_assoc ((PowerSeries.X : PowerSeries ℚ) ^ 4) (Bprod 10 M), hprod]
    have hR : (PowerSeries.X : PowerSeries ℚ) ^ 4 * Bprod 10 M * (fProd 100 (3 * M) * qpiSumSer 20 M) =
        Bprod 10 M * (fProd 100 (3 * M) * ((PowerSeries.X : PowerSeries ℚ) ^ 4 * qpiSumSer 20 M)) := by
      ring
    rwa [hL, hR] at hq
  have hP4_mid : AgreeUpTo N (fProd 100 M * ((PowerSeries.X : PowerSeries ℚ) ^ 4 * fProd 50 K * Aprod 10 K))
      (fProd 100 M * (Bprod 10 K * (-eulerP 4 M))) := by
    have h1 := agree_mul_left ((PowerSeries.X : PowerSeries ℚ) ^ 4)
      (agree_mul (agree_mul hf50 (agree_refl (fProd 100 M))) hA10_2)
    have h2 := agree_mul (agree_symm hB10)
      (agree_mul hf100 (agree_qpiSumSer_eulerP4 h2M))
    have h12 := agree_trans (agree_symm h1) (agree_trans hP4_pre h2)
    simpa [mul_assoc, mul_left_comm, mul_comm] using h12
  have hP4_neg : AgreeUpTo N (Bprod 10 K * (-eulerP 4 M))
      ((PowerSeries.X : PowerSeries ℚ) ^ 4 * fProd 50 K * Aprod 10 K) :=
    agree_symm (agree_cancel_unit hu100 hP4_mid)
  have hP4 : AgreeUpTo N (Bprod 10 K * eulerP 4 M)
      (-((PowerSeries.X : PowerSeries ℚ) ^ 4 * fProd 50 K * Aprod 10 K)) := by
    have := agree_neg hP4_neg
    simpa [mul_neg] using this
  -- eulerP 2 M
  have hP2 : AgreeUpTo N (eulerP 2 M) (-(PowerSeries.X : PowerSeries ℚ) ^ 2 * fProd 50 K) := by
    have h1 := agree_eulerP2 h2M
    have h2 := agree_mul_left (-(PowerSeries.X : PowerSeries ℚ) ^ 2) hf50_3
    exact agree_trans h1 h2
  -- Combine with agree_fProd2_eulerP
  have hdis := agree_trans hf2 (agree_fProd2_eulerP h2M)
  have hmul := agree_mul_right (Aprod 10 K * Bprod 10 K) hdis
  have hsum : AgreeUpTo N ((eulerP 0 M + eulerP 2 M + eulerP 4 M) * (Aprod 10 K * Bprod 10 K))
      (fProd 50 K * (Bprod 10 K ^ 2 - (PowerSeries.X : PowerSeries ℚ) ^ 2 * Aprod 10 K * Bprod 10 K -
        (PowerSeries.X : PowerSeries ℚ) ^ 4 * Aprod 10 K ^ 2)) := by
    have h0' := agree_mul_right (Bprod 10 K) hP0
    have h2' := agree_mul_right (Aprod 10 K * Bprod 10 K) hP2
    have h4' := agree_mul_right (Aprod 10 K) hP4
    have hcomb := agree_add (agree_add h0' h2') h4'
    have hL_eq : (eulerP 0 M + eulerP 2 M + eulerP 4 M) * (Aprod 10 K * Bprod 10 K) =
        Aprod 10 K * eulerP 0 M * Bprod 10 K + eulerP 2 M * (Aprod 10 K * Bprod 10 K) +
          Bprod 10 K * eulerP 4 M * Aprod 10 K := by ring
    have hR_eq : fProd 50 K * Bprod 10 K * Bprod 10 K +
        -(PowerSeries.X : PowerSeries ℚ) ^ 2 * fProd 50 K * (Aprod 10 K * Bprod 10 K) +
        -((PowerSeries.X : PowerSeries ℚ) ^ 4 * fProd 50 K * Aprod 10 K) * Aprod 10 K =
        fProd 50 K * (Bprod 10 K ^ 2 - (PowerSeries.X : PowerSeries ℚ) ^ 2 * Aprod 10 K * Bprod 10 K -
          (PowerSeries.X : PowerSeries ℚ) ^ 4 * Aprod 10 K ^ 2) := by ring
    rw [← hL_eq, hR_eq] at hcomb
    exact hcomb
  have hfin := agree_trans hmul hsum
  simpa [mul_assoc] using hfin

private lemma agree_fProd2_R10 {N K : ℕ} (hK : N + 1 ≤ K) :
    AgreeUpTo N (fProd 2 K * i2q (R 10 K))
      (fProd 50 K * (1 - uSer K - uSer K ^ 2)) := by
  have hw := agree_watson_fProd2 hK
  have huB : PowerSeries.coeff 0 (Bprod 10 K ^ 2) ≠ 0 := by
    rw [sq, coeff_zero_mul', coeff_zero_Bprod _ _ (by omega)]; norm_num
  have hRB : i2q (R 10 K) * Bprod 10 K = Aprod 10 K := i2q_R_mul_Bprod (by omega)
  have hL : fProd 2 K * Aprod 10 K * Bprod 10 K = Bprod 10 K ^ 2 * (fProd 2 K * i2q (R 10 K)) := by
    rw [← hRB]; ring
  have hR : fProd 50 K * (Bprod 10 K ^ 2 - (PowerSeries.X : PowerSeries ℚ) ^ 2 * Aprod 10 K * Bprod 10 K -
      (PowerSeries.X : PowerSeries ℚ) ^ 4 * Aprod 10 K ^ 2) =
      Bprod 10 K ^ 2 * (fProd 50 K * (1 - uSer K - uSer K ^ 2)) := by
    rw [← hRB]
    unfold uSer
    ring
  rw [hL, hR] at hw
  exact agree_cancel_unit huB hw

private lemma agree_fProd4_R20 {N K : ℕ} (hK : N + 1 ≤ K) :
    AgreeUpTo N (fProd 4 K * i2q (R 20 K))
      (fProd 100 K * (1 - vSer K - vSer K ^ 2)) := by
  have h2 := agree_substPow (by omega : 0 < 2) (agree_fProd2_R10 hK)
  rw [map_mul, substPow_fProd (by omega), substPow_i2q (by omega), substPow_R (by omega),
    map_mul, substPow_fProd (by omega), map_sub, map_sub, map_one, map_pow,
    substPow2_uSer K] at h2
  norm_num at h2
  intro d hd
  exact h2 d (by omega)

-- Part 4: Modular equation of degree 2 via mod-10 dissection

private def SupportedMod10 (r : ℕ) (F : PowerSeries ℚ) : Prop :=
  ∀ d, PowerSeries.coeff d F ≠ 0 → d % 10 = r

private lemma supportedMod10_zero (r : ℕ) : SupportedMod10 r 0 := by
  intro d hd; simp at hd

private lemma supportedMod10_add {r : ℕ} {F G : PowerSeries ℚ}
    (hF : SupportedMod10 r F) (hG : SupportedMod10 r G) : SupportedMod10 r (F + G) := by
  intro d hd
  rw [map_add] at hd
  by_cases h1 : PowerSeries.coeff d F = 0
  · rw [h1, zero_add] at hd; exact hG d hd
  · exact hF d h1

private lemma supportedMod10_neg {r : ℕ} {F : PowerSeries ℚ} (hF : SupportedMod10 r F) :
    SupportedMod10 r (-F) := by
  intro d hd
  rw [map_neg, neg_ne_zero] at hd
  exact hF d hd

private lemma supportedMod10_sub {r : ℕ} {F G : PowerSeries ℚ}
    (hF : SupportedMod10 r F) (hG : SupportedMod10 r G) : SupportedMod10 r (F - G) := by
  rw [sub_eq_add_neg]
  exact supportedMod10_add hF (supportedMod10_neg hG)

private lemma supportedMod10_C_mul {r : ℕ} (c : ℚ) {F : PowerSeries ℚ}
    (hF : SupportedMod10 r F) : SupportedMod10 r (PowerSeries.C c * F) := by
  intro d hd
  rw [PowerSeries.coeff_C_mul] at hd
  exact hF d (right_ne_zero_of_mul hd)

private lemma supportedMod10_X_pow (m : ℕ) :
    SupportedMod10 (m % 10) ((PowerSeries.X : PowerSeries ℚ) ^ m) := by
  intro d hd
  rw [PowerSeries.coeff_X_pow] at hd
  by_cases hdm : d = m
  · subst hdm; rfl
  · simp [hdm] at hd

private lemma supportedMod10_mul {r1 r2 : ℕ} {F G : PowerSeries ℚ}
    (hF : SupportedMod10 r1 F) (hG : SupportedMod10 r2 G) :
    SupportedMod10 ((r1 + r2) % 10) (F * G) := by
  intro d hd
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a F * PowerSeries.coeff b G)] at hd
  obtain ⟨e, he, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hle : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have h1 := hF e (left_ne_zero_of_mul hterm)
  have h2 := hG (d - e) (right_ne_zero_of_mul hterm)
  omega

private lemma supportedMod10_pow {r m : ℕ} {F : PowerSeries ℚ}
    (hF : SupportedMod10 r F) : SupportedMod10 ((m * r) % 10) (F ^ m) := by
  induction m with
  | zero =>
    simpa using supportedMod10_X_pow 0
  | succ m ih =>
    rw [pow_succ]
    have hm := supportedMod10_mul ih hF
    rwa [show ((m * r) % 10 + r) % 10 = ((m + 1) * r) % 10 by
      simp [add_mul, Nat.add_mod]] at hm

private lemma supportedMod10_substPow10 {k : ℕ} (hk0 : 0 < k) (hk10 : 10 ∣ k)
    (F : PowerSeries ℚ) : SupportedMod10 0 (substPow hk0 F) := by
  intro d hd
  rw [substPow_coeff] at hd
  by_cases hdvd : k ∣ d
  · exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans hk10 hdvd)
  · simp [hdvd] at hd

private lemma supportedMod10_sum {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, SupportedMod10 r (f i)) : SupportedMod10 r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportedMod10_zero]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha]
    exact supportedMod10_add (hf a (Finset.mem_insert_self a u))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma supportedMod10_extract {N r : ℕ} (hr : r = 0 ∨ r = 2 ∨ r = 4 ∨ r = 6 ∨ r = 8)
    {F0 F2 F4 F6 F8 G0 G2 G4 G6 G8 : PowerSeries ℚ}
    (hF0 : SupportedMod10 0 F0) (hF2 : SupportedMod10 2 F2) (hF4 : SupportedMod10 4 F4)
    (hF6 : SupportedMod10 6 F6) (hF8 : SupportedMod10 8 F8)
    (hG0 : SupportedMod10 0 G0) (hG2 : SupportedMod10 2 G2) (hG4 : SupportedMod10 4 G4)
    (hG6 : SupportedMod10 6 G6) (hG8 : SupportedMod10 8 G8)
    (hEq : AgreeUpTo N (F0 + F2 + F4 + F6 + F8) (G0 + G2 + G4 + G6 + G8)) :
    AgreeUpTo N (if r = 0 then F0 else if r = 2 then F2 else if r = 4 then F4
      else if r = 6 then F6 else F8)
      (if r = 0 then G0 else if r = 2 then G2 else if r = 4 then G4
      else if r = 6 then G6 else G8) := by
  intro d hd
  have hzero : ∀ {a : ℕ} {H : PowerSeries ℚ}, SupportedMod10 a H → d % 10 ≠ a →
      PowerSeries.coeff d H = 0 := by
    intro a H hH hne
    by_contra hnz
    exact hne (hH d hnz)
  have hfull := hEq d hd
  simp only [map_add] at hfull
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · simp only [↓reduceIte]
    by_cases hd0 : d % 10 = 0
    · rw [hzero hF2 (by omega), hzero hF4 (by omega), hzero hF6 (by omega), hzero hF8 (by omega),
        hzero hG2 (by omega), hzero hG4 (by omega), hzero hG6 (by omega), hzero hG8 (by omega)] at hfull
      simpa using hfull
    · rw [hzero hF0 hd0, hzero hG0 hd0]
  · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
    by_cases hd2 : d % 10 = 2
    · rw [hzero hF0 (by omega), hzero hF4 (by omega), hzero hF6 (by omega), hzero hF8 (by omega),
        hzero hG0 (by omega), hzero hG4 (by omega), hzero hG6 (by omega), hzero hG8 (by omega)] at hfull
      simpa using hfull
    · rw [hzero hF2 hd2, hzero hG2 hd2]
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hd4 : d % 10 = 4
    · rw [hzero hF0 (by omega), hzero hF2 (by omega), hzero hF6 (by omega), hzero hF8 (by omega),
        hzero hG0 (by omega), hzero hG2 (by omega), hzero hG6 (by omega), hzero hG8 (by omega)] at hfull
      simpa using hfull
    · rw [hzero hF4 hd4, hzero hG4 hd4]
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hd6 : d % 10 = 6
    · rw [hzero hF0 (by omega), hzero hF2 (by omega), hzero hF4 (by omega), hzero hF8 (by omega),
        hzero hG0 (by omega), hzero hG2 (by omega), hzero hG4 (by omega), hzero hG8 (by omega)] at hfull
      simpa using hfull
    · rw [hzero hF6 hd6, hzero hG6 hd6]
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    by_cases hd8 : d % 10 = 8
    · rw [hzero hF0 (by omega), hzero hF2 (by omega), hzero hF4 (by omega), hzero hF6 (by omega),
        hzero hG0 (by omega), hzero hG2 (by omega), hzero hG4 (by omega), hzero hG6 (by omega)] at hfull
      simpa using hfull
    · rw [hzero hF8 hd8, hzero hG8 hd8]

private noncomputable def phi2A (K : ℕ) : PowerSeries ℚ :=
  -PowerSeries.C 2 * ∑ m ∈ (Finset.Icc 1 K).filter (fun m => m % 5 = 1 ∨ m % 5 = 4),
    (-1 : PowerSeries ℚ) ^ m * (PowerSeries.X : PowerSeries ℚ) ^ (2 * m ^ 2)

private noncomputable def phi2B (K : ℕ) : PowerSeries ℚ :=
  PowerSeries.C 2 * ∑ m ∈ (Finset.Icc 1 K).filter (fun m => m % 5 = 2 ∨ m % 5 = 3),
    (-1 : PowerSeries ℚ) ^ m * (PowerSeries.X : PowerSeries ℚ) ^ (2 * m ^ 2)

private lemma supportedMod10_phi2A (K : ℕ) : SupportedMod10 2 (phi2A K) := by
  unfold phi2A
  rw [show (-PowerSeries.C 2 : PowerSeries ℚ) = PowerSeries.C (-2) by simp]
  refine supportedMod10_C_mul (-2) (supportedMod10_sum 2 _ _ fun m hm => ?_)
  have hm5 := (Finset.mem_filter.mp hm).2
  have hexp : (2 * m ^ 2) % 10 = 2 := by
    have hmod : (2 * m ^ 2) % 10 = (2 * (m % 10) ^ 2) % 10 := by
      have : m ^ 2 % 10 = (m % 10) ^ 2 % 10 := by simp [sq, Nat.mul_mod]
      omega
    have hm10 : m % 10 = 1 ∨ m % 10 = 4 ∨ m % 10 = 6 ∨ m % 10 = 9 := by omega
    rw [hmod]
    rcases hm10 with h | h | h | h <;> rw [h] <;> decide
  rw [show (-1 : PowerSeries ℚ) ^ m = PowerSeries.C ((-1 : ℚ) ^ m) by simp]
  have hxp := supportedMod10_X_pow (2 * m ^ 2)
  rw [hexp] at hxp
  exact supportedMod10_C_mul _ hxp

private lemma supportedMod10_phi2B (K : ℕ) : SupportedMod10 8 (phi2B K) := by
  unfold phi2B
  refine supportedMod10_C_mul 2 (supportedMod10_sum 8 _ _ fun m hm => ?_)
  have hm5 := (Finset.mem_filter.mp hm).2
  have hexp : (2 * m ^ 2) % 10 = 8 := by
    have hmod : (2 * m ^ 2) % 10 = (2 * (m % 10) ^ 2) % 10 := by
      have : m ^ 2 % 10 = (m % 10) ^ 2 % 10 := by simp [sq, Nat.mul_mod]
      omega
    have hm10 : m % 10 = 2 ∨ m % 10 = 3 ∨ m % 10 = 7 ∨ m % 10 = 8 := by omega
    rw [hmod]
    rcases hm10 with h | h | h | h <;> rw [h] <;> decide
  rw [show (-1 : PowerSeries ℚ) ^ m = PowerSeries.C ((-1 : ℚ) ^ m) by simp]
  have hxp := supportedMod10_X_pow (2 * m ^ 2)
  rw [hexp] at hxp
  exact supportedMod10_C_mul _ hxp

private lemma supportedMod10_R10 (K : ℕ) : SupportedMod10 0 (i2q (R 10 K)) := by
  rw [show R 10 K = substPow (by omega : 0 < 10) (R 1 K) by rw [substPow_R (by omega)]]
  rw [← substPow_i2q (by omega : 0 < 10)]
  exact supportedMod10_substPow10 (by omega) (dvd_refl 10) _

private lemma supportedMod10_R20 (K : ℕ) : SupportedMod10 0 (i2q (R 20 K)) := by
  rw [show R 20 K = substPow (by omega : 0 < 20) (R 1 K) by rw [substPow_R (by omega)]]
  rw [← substPow_i2q (by omega : 0 < 20)]
  exact supportedMod10_substPow10 (by omega) (by omega) _

private lemma supportedMod10_phi50 (K : ℕ) : SupportedMod10 0 (i2q (phiNeg 50 K)) := by
  rw [show phiNeg 50 K = substPow (by omega : 0 < 50) (phiNeg 1 K) by rw [substPow_phiNeg (by omega)]]
  rw [← substPow_i2q (by omega : 0 < 50)]
  exact supportedMod10_substPow10 (by omega) (by omega) _

private lemma supportedMod10_uSer (K : ℕ) : SupportedMod10 2 (uSer K) := by
  unfold uSer
  exact supportedMod10_mul (supportedMod10_X_pow 2) (supportedMod10_R10 K)

private lemma supportedMod10_vSer (K : ℕ) : SupportedMod10 4 (vSer K) := by
  unfold vSer
  exact supportedMod10_mul (supportedMod10_X_pow 4) (supportedMod10_R20 K)

private lemma agree_phi2_split {N K : ℕ} (hK : 5 * (N + 1) ≤ K) :
    AgreeUpTo N (i2q (phiNeg 2 K)) (i2q (phiNeg 50 K) - phi2A K + phi2B K) := by
  have h50 : AgreeUpTo N (i2q (phiNeg 50 (K / 5))) (i2q (phiNeg 50 K)) :=
    agree_i2q (agree_phiNeg_mono (by omega) (Nat.le_div_iff_mul_le (by omega) |>.mpr
      (by linarith)) (Nat.div_le_self K 5))
  have hsum_split :
      (∑ m ∈ Finset.Icc 1 K, (-1 : PowerSeries ℚ) ^ m * (PowerSeries.X : PowerSeries ℚ) ^ (2 * m ^ 2)) =
      (∑ m ∈ (Finset.Icc 1 K).filter (fun m => m % 5 = 0),
        (-1 : PowerSeries ℚ) ^ m * (PowerSeries.X : PowerSeries ℚ) ^ (2 * m ^ 2)) +
      (∑ m ∈ (Finset.Icc 1 K).filter (fun m => m % 5 = 1 ∨ m % 5 = 4),
        (-1 : PowerSeries ℚ) ^ m * (PowerSeries.X : PowerSeries ℚ) ^ (2 * m ^ 2)) +
      (∑ m ∈ (Finset.Icc 1 K).filter (fun m => m % 5 = 2 ∨ m % 5 = 3),
        (-1 : PowerSeries ℚ) ^ m * (PowerSeries.X : PowerSeries ℚ) ^ (2 * m ^ 2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 K) (fun m => m % 5 = 0)]
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 K).filter (fun m => ¬ m % 5 = 0))
      (fun m => m % 5 = 1 ∨ m % 5 = 4)]
    congr 1
    · rw [Finset.filter_filter]
      refine Finset.sum_congr (by ext m; simp; omega) fun _ _ => rfl
    · rw [Finset.filter_filter]
      refine Finset.sum_congr (by ext m; simp; omega) fun _ _ => rfl
  have h0_eq : (∑ m ∈ (Finset.Icc 1 K).filter (fun m => m % 5 = 0),
      (-1 : PowerSeries ℚ) ^ m * (PowerSeries.X : PowerSeries ℚ) ^ (2 * m ^ 2)) =
      ∑ j ∈ Finset.Icc 1 (K / 5),
        (-1 : PowerSeries ℚ) ^ j * (PowerSeries.X : PowerSeries ℚ) ^ (50 * j ^ 2) := by
    refine Finset.sum_bij (fun m _ => m / 5) ?_ ?_ ?_ ?_
    · intro m hm
      have hm' := Finset.mem_filter.mp hm
      have hmI := Finset.mem_Icc.mp hm'.1
      have hm5 := hm'.2
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_div_right hmI.2⟩
    · intro m1 hm1 m2 hm2 heq
      have h1 := (Finset.mem_filter.mp hm1).2
      have h2 := (Finset.mem_filter.mp hm2).2
      omega
    · intro j hj
      have hjI := Finset.mem_Icc.mp hj
      have hjK : 5 * j ≤ K := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le (by omega)).mp hjI.2
      refine ⟨5 * j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjK⟩, by omega⟩, by omega⟩
    · intro m hm
      have hm5 := (Finset.mem_filter.mp hm).2
      have hdiv : m = 5 * (m / 5) := by omega
      have hpow : (-1 : PowerSeries ℚ) ^ m = (-1 : PowerSeries ℚ) ^ (m / 5) := by
        conv_lhs => rw [hdiv, pow_mul]
        have hodd : (-1 : PowerSeries ℚ) ^ 5 = -1 := by norm_num
        rw [hodd]
      have hexp : 2 * m ^ 2 = 50 * (m / 5) ^ 2 := by
        conv_lhs => rw [hdiv]
        ring
      rw [hpow, hexp]
  have heq : i2q (phiNeg 2 K) = i2q (phiNeg 50 (K / 5)) - phi2A K + phi2B K := by
    unfold phiNeg phi2A phi2B
    simp only [map_add, map_one, map_mul, map_ofNat, map_sum, map_pow, map_neg, i2q_X]
    rw [hsum_split, h0_eq]
    ring
  rw [heq]
  exact agree_add (agree_sub h50 (agree_refl _)) (agree_refl _)

private lemma agree_phiNeg_fProd' {s N K : ℕ} (hs : 1 ≤ s) (hK : 2 * N + 2 ≤ K) :
    AgreeUpTo N (i2q (phiNeg s K) * fProd (2 * s) K) (fProd s K ^ 2) :=
  agree_trans (agree_phiNeg_fProd hs hK)
    (agree_pow 2 (agree_symm (agree_fProd_mono hs (by omega) (by omega))))

private lemma agree_phi2_phi50_rel {N K : ℕ} (hK : 2 * N + 2 ≤ K) :
    AgreeUpTo N (i2q (phiNeg 2 K) * uSer K ^ 2 * (1 - vSer K - vSer K ^ 2))
      (i2q (phiNeg 50 K) * vSer K * (1 - uSer K - uSer K ^ 2) ^ 2) := by
  have hK1 : N + 1 ≤ K := by omega
  have hpf2 : AgreeUpTo N (i2q (phiNeg 2 K) * fProd 4 K) (fProd 2 K ^ 2) :=
    agree_phiNeg_fProd' (by omega) hK
  have hpf50 : AgreeUpTo N (i2q (phiNeg 50 K) * fProd 100 K) (fProd 50 K ^ 2) :=
    agree_phiNeg_fProd' (by omega) hK
  have hw2 := agree_fProd2_R10 hK1
  have hw4 := agree_fProd4_R20 hK1
  have h1 : AgreeUpTo N (i2q (phiNeg 2 K) * fProd 4 K * i2q (R 20 K) * i2q (R 10 K) ^ 2)
      ((fProd 2 K * i2q (R 10 K)) ^ 2 * i2q (R 20 K)) := by
    have h1a := agree_mul_right (i2q (R 20 K) * i2q (R 10 K) ^ 2) hpf2
    have hL : i2q (phiNeg 2 K) * fProd 4 K * (i2q (R 20 K) * i2q (R 10 K) ^ 2) =
        i2q (phiNeg 2 K) * fProd 4 K * i2q (R 20 K) * i2q (R 10 K) ^ 2 := by ring
    have hR : fProd 2 K ^ 2 * (i2q (R 20 K) * i2q (R 10 K) ^ 2) =
        (fProd 2 K * i2q (R 10 K)) ^ 2 * i2q (R 20 K) := by ring
    rwa [hL, hR] at h1a
  have h2 : AgreeUpTo N ((fProd 2 K * i2q (R 10 K)) ^ 2 * i2q (R 20 K))
      (fProd 50 K ^ 2 * (1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K)) := by
    have h2a := agree_mul_right (i2q (R 20 K)) (agree_pow 2 hw2)
    have hR : (fProd 50 K * (1 - uSer K - uSer K ^ 2)) ^ 2 * i2q (R 20 K) =
        fProd 50 K ^ 2 * (1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K) := by ring
    rwa [hR] at h2a
  have h3 : AgreeUpTo N (fProd 50 K ^ 2 * (1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K))
      (fProd 100 K * (i2q (phiNeg 50 K) * (1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K))) := by
    have h3a := agree_mul_right ((1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K)) (agree_symm hpf50)
    have hL : fProd 50 K ^ 2 * ((1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K)) =
        fProd 50 K ^ 2 * (1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K) := by ring
    have hR : i2q (phiNeg 50 K) * fProd 100 K * ((1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K)) =
        fProd 100 K * (i2q (phiNeg 50 K) * (1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K)) := by ring
    rwa [hL, hR] at h3a
  have h4 : AgreeUpTo N (i2q (phiNeg 2 K) * fProd 4 K * i2q (R 20 K) * i2q (R 10 K) ^ 2)
      (fProd 100 K * (i2q (phiNeg 2 K) * (1 - vSer K - vSer K ^ 2) * i2q (R 10 K) ^ 2)) := by
    have h4a := agree_mul_right (i2q (phiNeg 2 K) * i2q (R 10 K) ^ 2) hw4
    have hL : fProd 4 K * i2q (R 20 K) * (i2q (phiNeg 2 K) * i2q (R 10 K) ^ 2) =
        i2q (phiNeg 2 K) * fProd 4 K * i2q (R 20 K) * i2q (R 10 K) ^ 2 := by ring
    have hR : fProd 100 K * (1 - vSer K - vSer K ^ 2) * (i2q (phiNeg 2 K) * i2q (R 10 K) ^ 2) =
        fProd 100 K * (i2q (phiNeg 2 K) * (1 - vSer K - vSer K ^ 2) * i2q (R 10 K) ^ 2) := by ring
    rwa [hL, hR] at h4a
  have h5 := agree_trans (agree_symm h4) (agree_trans h1 (agree_trans h2 h3))
  have hu100 : PowerSeries.coeff 0 (fProd 100 K) ≠ 0 := by
    rw [coeff_zero_fProd _ _ (by omega)]; norm_num
  have h6 := agree_cancel_unit hu100 h5
  have h7 := agree_mul_left ((PowerSeries.X : PowerSeries ℚ) ^ 4) h6
  have hL : (PowerSeries.X : PowerSeries ℚ) ^ 4 *
      (i2q (phiNeg 2 K) * (1 - vSer K - vSer K ^ 2) * i2q (R 10 K) ^ 2) =
      i2q (phiNeg 2 K) * uSer K ^ 2 * (1 - vSer K - vSer K ^ 2) := by
    unfold uSer; ring
  have hR : (PowerSeries.X : PowerSeries ℚ) ^ 4 *
      (i2q (phiNeg 50 K) * (1 - uSer K - uSer K ^ 2) ^ 2 * i2q (R 20 K)) =
      i2q (phiNeg 50 K) * vSer K * (1 - uSer K - uSer K ^ 2) ^ 2 := by
    unfold vSer; ring
  rwa [hL, hR] at h7

private lemma agree_mod10_dissect {N K : ℕ} (hK : 5 * (N + 1) ≤ K) :
    AgreeUpTo N (phi2A K * uSer K ^ 2 * vSer K - phi2B K * uSer K ^ 2 * vSer K ^ 2)
      (2 * i2q (phiNeg 50 K) * uSer K ^ 3 * vSer K) ∧
    AgreeUpTo N (phi2B K * uSer K ^ 2 - i2q (phiNeg 50 K) * uSer K ^ 2 * vSer K ^ 2)
      (i2q (phiNeg 50 K) * uSer K ^ 4 * vSer K) ∧
    AgreeUpTo N (i2q (phiNeg 50 K) * uSer K ^ 2 + phi2A K * uSer K ^ 2 * vSer K ^ 2)
      (i2q (phiNeg 50 K) * vSer K) ∧
    AgreeUpTo N (-phi2A K * uSer K ^ 2 - phi2B K * uSer K ^ 2 * vSer K)
      (-2 * i2q (phiNeg 50 K) * uSer K * vSer K) := by
  have h2K : 2 * N + 2 ≤ K := by omega
  have hrel := agree_phi2_phi50_rel h2K
  have hspl := agree_phi2_split hK
  set phi50 := i2q (phiNeg 50 K)
  set A := phi2A K
  set B := phi2B K
  set u := uSer K
  set v := vSer K
  have hrel' : AgreeUpTo N ((phi50 - A + B) * (u ^ 2 * (1 - v - v ^ 2)))
      (phi50 * v * (1 - u - u ^ 2) ^ 2) := by
    have hrel_a : AgreeUpTo N (i2q (phiNeg 2 K) * (u ^ 2 * (1 - v - v ^ 2)))
        (phi50 * v * (1 - u - u ^ 2) ^ 2) := by
      rw [← mul_assoc]; exact hrel
    exact agree_trans (agree_mul_right (u ^ 2 * (1 - v - v ^ 2)) (agree_symm hspl)) hrel_a
  have hL_eq : (phi50 - A + B) * (u ^ 2 * (1 - v - v ^ 2)) =
      (A * u ^ 2 * v - B * u ^ 2 * v ^ 2) +
      (B * u ^ 2 - phi50 * u ^ 2 * v ^ 2) +
      (phi50 * u ^ 2 + A * u ^ 2 * v ^ 2) +
      (-A * u ^ 2 - B * u ^ 2 * v) +
      (-phi50 * u ^ 2 * v) := by ring
  have hR_eq : phi50 * v * (1 - u - u ^ 2) ^ 2 =
      (2 * phi50 * u ^ 3 * v) +
      (phi50 * u ^ 4 * v) +
      (phi50 * v) +
      (-2 * phi50 * u * v) +
      (-phi50 * u ^ 2 * v) := by ring
  rw [hL_eq, hR_eq] at hrel'
  have s0 : SupportedMod10 0 phi50 := supportedMod10_phi50 K
  have sA : SupportedMod10 2 A := supportedMod10_phi2A K
  have sB : SupportedMod10 8 B := supportedMod10_phi2B K
  have su : SupportedMod10 2 u := supportedMod10_uSer K
  have sv : SupportedMod10 4 v := supportedMod10_vSer K
  have su2 : SupportedMod10 4 (u ^ 2) := supportedMod10_pow (m := 2) su
  have su3 : SupportedMod10 6 (u ^ 3) := supportedMod10_pow (m := 3) su
  have su4 : SupportedMod10 8 (u ^ 4) := supportedMod10_pow (m := 4) su
  have sv2 : SupportedMod10 8 (v ^ 2) := supportedMod10_pow (m := 2) sv
  have mL0 : SupportedMod10 0 (A * u ^ 2 * v - B * u ^ 2 * v ^ 2) :=
    supportedMod10_sub (supportedMod10_mul (supportedMod10_mul sA su2) sv)
      (supportedMod10_mul (supportedMod10_mul sB su2) sv2)
  have mL2 : SupportedMod10 2 (B * u ^ 2 - phi50 * u ^ 2 * v ^ 2) :=
    supportedMod10_sub (supportedMod10_mul sB su2)
      (supportedMod10_mul (supportedMod10_mul s0 su2) sv2)
  have mL4 : SupportedMod10 4 (phi50 * u ^ 2 + A * u ^ 2 * v ^ 2) :=
    supportedMod10_add (supportedMod10_mul s0 su2)
      (supportedMod10_mul (supportedMod10_mul sA su2) sv2)
  have mL6 : SupportedMod10 6 (-A * u ^ 2 - B * u ^ 2 * v) := by
    rw [show -A * u ^ 2 - B * u ^ 2 * v = -(A * u ^ 2) - B * u ^ 2 * v by ring]
    exact supportedMod10_sub (supportedMod10_neg (supportedMod10_mul sA su2))
      (supportedMod10_mul (supportedMod10_mul sB su2) sv)
  have mL8 : SupportedMod10 8 (-phi50 * u ^ 2 * v) := by
    rw [show -phi50 * u ^ 2 * v = -(phi50 * u ^ 2 * v) by ring]
    exact supportedMod10_neg (supportedMod10_mul (supportedMod10_mul s0 su2) sv)
  have mR0 : SupportedMod10 0 (2 * phi50 * u ^ 3 * v) := by
    rw [show 2 * phi50 * u ^ 3 * v = PowerSeries.C 2 * (phi50 * u ^ 3 * v) by
      rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl]; ring]
    exact supportedMod10_C_mul 2 (supportedMod10_mul (supportedMod10_mul s0 su3) sv)
  have mR2 : SupportedMod10 2 (phi50 * u ^ 4 * v) :=
    supportedMod10_mul (supportedMod10_mul s0 su4) sv
  have mR4 : SupportedMod10 4 (phi50 * v) :=
    supportedMod10_mul s0 sv
  have mR6 : SupportedMod10 6 (-2 * phi50 * u * v) := by
    rw [show -2 * phi50 * u * v = PowerSeries.C (-2) * (phi50 * u * v) by
      rw [map_neg, show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl]; ring]
    exact supportedMod10_C_mul (-2) (supportedMod10_mul (supportedMod10_mul s0 su) sv)
  have e0 := supportedMod10_extract (Or.inl rfl) mL0 mL2 mL4 mL6 mL8 mR0 mR2 mR4 mR6 mL8 hrel'
  have e2 := supportedMod10_extract (Or.inr (Or.inl rfl)) mL0 mL2 mL4 mL6 mL8 mR0 mR2 mR4 mR6 mL8 hrel'
  have e4 := supportedMod10_extract (Or.inr (Or.inr (Or.inl rfl))) mL0 mL2 mL4 mL6 mL8 mR0 mR2 mR4 mR6 mL8 hrel'
  have e6 := supportedMod10_extract (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) mL0 mL2 mL4 mL6 mL8 mR0 mR2 mR4 mR6 mL8 hrel'
  simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte] at e0 e2 e4 e6
  exact ⟨e0, e2, e4, e6⟩

private lemma agree_mod_eq_deg2 {N K : ℕ} (hK : 5 * (N + 1) ≤ K) :
    AgreeUpTo N (vSer K - uSer K ^ 2) (uSer K * vSer K ^ 2 * (vSer K + uSer K ^ 2)) := by
  obtain ⟨h0, _, h4, h6⟩ := agree_mod10_dissect hK
  set phi50 := i2q (phiNeg 50 K)
  set A := phi2A K
  set B := phi2B K
  set u := uSer K
  set v := vSer K
  have hcomb : AgreeUpTo N (( -A * u ^ 2 - B * u ^ 2 * v) * v - (A * u ^ 2 * v - B * u ^ 2 * v ^ 2))
      ((-2 * phi50 * u * v) * v - 2 * phi50 * u ^ 3 * v) :=
    agree_sub (agree_mul_right v h6) h0
  have hL1 : (-A * u ^ 2 - B * u ^ 2 * v) * v - (A * u ^ 2 * v - B * u ^ 2 * v ^ 2) =
      -(2 * A * u ^ 2 * v) := by ring
  have hR1 : (-2 * phi50 * u * v) * v - 2 * phi50 * u ^ 3 * v =
      -(2 * phi50 * u * v * (v + u ^ 2)) := by ring
  rw [hL1, hR1] at hcomb
  have hAv : AgreeUpTo N (2 * A * u ^ 2 * v) (2 * phi50 * u * v * (v + u ^ 2)) := by
    simpa using agree_neg hcomb
  have hAv2 := agree_mul_right v hAv
  have h4' := agree_mul_left (2 : PowerSeries ℚ) h4
  have h4'' : AgreeUpTo N (2 * phi50 * (v - u ^ 2)) (2 * A * u ^ 2 * v * v) := by
    have heq1 : 2 * phi50 * (v - u ^ 2) = 2 * (phi50 * v) - 2 * (phi50 * u ^ 2) := by ring
    have heq2 : 2 * A * u ^ 2 * v * v = 2 * (phi50 * u ^ 2 + A * u ^ 2 * v ^ 2) - 2 * (phi50 * u ^ 2) := by
      ring
    rw [heq1, heq2]
    exact agree_sub (agree_symm h4') (agree_refl _)
  have hfin := agree_trans h4'' hAv2
  have hL_fin : 2 * phi50 * (v - u ^ 2) = 2 * phi50 * (v - u ^ 2) := rfl
  have hR_fin : 2 * phi50 * u * v * (v + u ^ 2) * v =
      2 * phi50 * (u * v ^ 2 * (v + u ^ 2)) := by ring
  rw [hR_fin] at hfin
  have hu2 : PowerSeries.coeff 0 (2 * phi50) ≠ 0 := by
    rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul]
    dsimp only [phi50]
    rw [coeff_zero_phiNeg _ _ (by omega)]
    norm_num
  exact agree_cancel_unit hu2 hfin

private lemma agree_phi2A_mul_u {N K : ℕ} (hK : 5 * (N + 11) ≤ K) :
    AgreeUpTo N (phi2A K * uSer K) (i2q (phiNeg 50 K) * (uSer K ^ 2 + vSer K)) := by
  have hK' : 5 * ((N + 10) + 1) ≤ K := by omega
  obtain ⟨_, _, h4, _⟩ := agree_mod10_dissect hK'
  have hm := agree_mod_eq_deg2 hK'
  set phi50 := i2q (phiNeg 50 K)
  set A := phi2A K
  set u := uSer K
  set v := vSer K
  have h4' : AgreeUpTo (N + 10) (A * u ^ 2 * v ^ 2) (phi50 * (v - u ^ 2)) := by
    have heq1 : A * u ^ 2 * v ^ 2 = (phi50 * u ^ 2 + A * u ^ 2 * v ^ 2) - phi50 * u ^ 2 := by ring
    have heq2 : phi50 * (v - u ^ 2) = phi50 * v - phi50 * u ^ 2 := by ring
    rw [heq1, heq2]
    exact agree_sub h4 (agree_refl _)
  have hcomb := agree_trans h4' (agree_mul_left phi50 hm)
  have hX10 : AgreeUpTo (N + 10) ((PowerSeries.X : PowerSeries ℚ) ^ 10 *
      (i2q (R 10 K) * i2q (R 20 K) ^ 2 * (A * u)))
      ((PowerSeries.X : PowerSeries ℚ) ^ 10 *
        (i2q (R 10 K) * i2q (R 20 K) ^ 2 * (phi50 * (u ^ 2 + v)))) := by
    have hL : (PowerSeries.X : PowerSeries ℚ) ^ 10 * (i2q (R 10 K) * i2q (R 20 K) ^ 2 * (A * u)) =
        A * u ^ 2 * v ^ 2 := by
      dsimp only [u, v, uSer, vSer]; ring
    have hR : (PowerSeries.X : PowerSeries ℚ) ^ 10 *
        (i2q (R 10 K) * i2q (R 20 K) ^ 2 * (phi50 * (u ^ 2 + v))) =
        phi50 * (u * v ^ 2 * (v + u ^ 2)) := by
      dsimp only [u, v, uSer, vSer]; ring
    rwa [hL, hR]
  have hc1 := agree_X_pow_mul_cancel hX10
  have huR : PowerSeries.coeff 0 (i2q (R 10 K) * i2q (R 20 K) ^ 2) ≠ 0 := by
    have hR10 : PowerSeries.coeff 0 (i2q (R 10 K)) = 1 := by
      have : i2q (R 10 K) * Bprod 10 K = Aprod 10 K := i2q_R_mul_Bprod (by omega)
      have h0 := congrArg (PowerSeries.coeff 0) this
      rw [coeff_zero_mul', coeff_zero_Bprod _ _ (by omega), coeff_zero_Aprod _ _ (by omega)] at h0
      linarith
    have hR20 : PowerSeries.coeff 0 (i2q (R 20 K)) = 1 := by
      have : i2q (R 20 K) * Bprod 20 K = Aprod 20 K := i2q_R_mul_Bprod (by omega)
      have h0 := congrArg (PowerSeries.coeff 0) this
      rw [coeff_zero_mul', coeff_zero_Bprod _ _ (by omega), coeff_zero_Aprod _ _ (by omega)] at h0
      linarith
    rw [coeff_zero_mul', sq, coeff_zero_mul', hR10, hR20]
    norm_num
  exact agree_cancel_unit huR hc1

private lemma agree_phi2B {N K : ℕ} (hK : 5 * (N + 5) ≤ K) :
    AgreeUpTo N (phi2B K) (i2q (phiNeg 50 K) * vSer K * (uSer K ^ 2 + vSer K)) := by
  have hK' : 5 * ((N + 4) + 1) ≤ K := by omega
  obtain ⟨_, h2, _, _⟩ := agree_mod10_dissect hK'
  set phi50 := i2q (phiNeg 50 K)
  set B := phi2B K
  set u := uSer K
  set v := vSer K
  have h2' : AgreeUpTo (N + 4) (B * u ^ 2) (phi50 * u ^ 2 * v * (u ^ 2 + v)) := by
    have heq1 : B * u ^ 2 = (B * u ^ 2 - phi50 * u ^ 2 * v ^ 2) + phi50 * u ^ 2 * v ^ 2 := by ring
    have heq2 : phi50 * u ^ 2 * v * (u ^ 2 + v) = phi50 * u ^ 4 * v + phi50 * u ^ 2 * v ^ 2 := by ring
    rw [heq1, heq2]
    exact agree_add h2 (agree_refl _)
  have hX4 : AgreeUpTo (N + 4) ((PowerSeries.X : PowerSeries ℚ) ^ 4 * (i2q (R 10 K) ^ 2 * B))
      ((PowerSeries.X : PowerSeries ℚ) ^ 4 * (i2q (R 10 K) ^ 2 * (phi50 * v * (u ^ 2 + v)))) := by
    have hL : (PowerSeries.X : PowerSeries ℚ) ^ 4 * (i2q (R 10 K) ^ 2 * B) = B * u ^ 2 := by
      dsimp only [u, uSer]; ring
    have hR : (PowerSeries.X : PowerSeries ℚ) ^ 4 * (i2q (R 10 K) ^ 2 * (phi50 * v * (u ^ 2 + v))) =
        phi50 * u ^ 2 * v * (u ^ 2 + v) := by
      dsimp only [u, uSer]; ring
    rwa [hL, hR]
  have hc1 := agree_X_pow_mul_cancel hX4
  have huR : PowerSeries.coeff 0 (i2q (R 10 K) ^ 2) ≠ 0 := by
    have hR10 : PowerSeries.coeff 0 (i2q (R 10 K)) = 1 := by
      have : i2q (R 10 K) * Bprod 10 K = Aprod 10 K := i2q_R_mul_Bprod (by omega)
      have h0 := congrArg (PowerSeries.coeff 0) this
      rw [coeff_zero_mul', coeff_zero_Bprod _ _ (by omega), coeff_zero_Aprod _ _ (by omega)] at h0
      linarith
    rw [sq, coeff_zero_mul', hR10]
    norm_num
  exact agree_cancel_unit huR hc1

-- Part 5: 5-root norm, cube extraction, and main theorem

private lemma substPow_Rinv {k s M : ℕ} (hk : 0 < k) :
    substPow hk (Rinv s M) = Rinv (k * s) M := by
  unfold Rinv
  rw [map_prod]
  refine Finset.prod_congr rfl fun n _ => ?_
  simp only [map_mul, map_sub, map_one, substPow_X_pow hk, substPow_geo hk, ← mul_assoc]

private noncomputable def ratCastHom : ℚ →+* ℂ where
  toFun := Rat.cast
  map_one' := Rat.cast_one
  map_zero' := Rat.cast_zero
  map_mul' := Rat.cast_mul
  map_add' := Rat.cast_add

private noncomputable def q2c : PowerSeries ℚ →+* PowerSeries ℂ :=
  PowerSeries.map ratCastHom

private lemma q2c_coeff (d : ℕ) (F : PowerSeries ℚ) :
    PowerSeries.coeff d (q2c F) = ((PowerSeries.coeff d F : ℚ) : ℂ) := by
  rw [q2c, PowerSeries.coeff_map]
  rfl

private lemma q2c_X : q2c (PowerSeries.X : PowerSeries ℚ) = PowerSeries.X := by
  simp [q2c]

private lemma agree_q2c {N : ℕ} {F G : PowerSeries ℚ} (h : AgreeUpTo N F G) :
    AgreeUpTo N (q2c F) (q2c G) := by
  intro d hd
  rw [q2c_coeff, q2c_coeff, h d hd]

private lemma agree_of_q2c {N : ℕ} {F G : PowerSeries ℚ} (h : AgreeUpTo N (q2c F) (q2c G)) :
    AgreeUpTo N F G := by
  intro d hd
  have h1 := h d hd
  rw [q2c_coeff, q2c_coeff] at h1
  exact Rat.cast_injective h1

private noncomputable def scaleFun (c : ℂ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun d => c ^ d * PowerSeries.coeff d F

private lemma scaleFun_coeff (c : ℂ) (d : ℕ) (F : PowerSeries ℂ) :
    PowerSeries.coeff d (scaleFun c F) = c ^ d * PowerSeries.coeff d F := by
  simp [scaleFun]

private lemma scaleFun_mul (c : ℂ) (F G : PowerSeries ℂ) :
    scaleFun c (F * G) = scaleFun c F * scaleFun c G := by
  ext d
  rw [scaleFun_coeff, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a F * PowerSeries.coeff b G),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a (scaleFun c F) * PowerSeries.coeff b (scaleFun c G)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hle : e ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  rw [scaleFun_coeff, scaleFun_coeff]
  have hpow : c ^ d = c ^ e * c ^ (d - e) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow]
  ring

private noncomputable def scale (c : ℂ) : PowerSeries ℂ →+* PowerSeries ℂ where
  toFun := scaleFun c
  map_one' := by
    ext d
    rw [scaleFun_coeff, PowerSeries.coeff_one]
    split_ifs with hd0
    · subst hd0; simp
    · simp
  map_zero' := by ext d; simp [scaleFun_coeff]
  map_mul' := scaleFun_mul c
  map_add' := fun F G => by
    ext d
    simp only [map_add, scaleFun_coeff]
    ring

private lemma scale_coeff (c : ℂ) (d : ℕ) (F : PowerSeries ℂ) :
    PowerSeries.coeff d (scale c F) = c ^ d * PowerSeries.coeff d F := by
  simp [scale, scaleFun]

private lemma agree_scale (c : ℂ) {N : ℕ} {F G : PowerSeries ℂ} (h : AgreeUpTo N F G) :
    AgreeUpTo N (scale c F) (scale c G) := by
  intro d hd
  rw [scale_coeff, scale_coeff, h d hd]

private lemma scale_C (c a : ℂ) : scale c (PowerSeries.C a) = PowerSeries.C a := by
  ext d
  rw [scale_coeff, PowerSeries.coeff_C]
  split_ifs with hd0
  · subst hd0; simp
  · simp

private lemma scale_X_pow (c : ℂ) (m : ℕ) :
    scale c ((PowerSeries.X : PowerSeries ℂ) ^ m) = PowerSeries.C (c ^ m) * PowerSeries.X ^ m := by
  ext d
  rw [scale_coeff, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_X_pow]
  split_ifs with hdm
  · subst hdm; simp
  · simp

private lemma scale_zeta_of_supportedMod10 {r : ℕ} {c : ℂ} (hc10 : c ^ 10 = 1)
    {F : PowerSeries ℚ} (hF : SupportedMod10 r F) :
    scale c (q2c F) = PowerSeries.C (c ^ r) * q2c F := by
  ext d
  rw [scale_coeff, PowerSeries.coeff_C_mul]
  simp_rw [q2c_coeff]
  by_cases h0 : PowerSeries.coeff d F = 0
  · rw [h0, Rat.cast_zero, mul_zero, mul_zero]
  · have hr := hF d h0
    have hd_eq : d = 10 * (d / 10) + r := by omega
    have hpow : c ^ d = c ^ r := by
      conv_lhs => rw [hd_eq, pow_add, pow_mul, hc10, one_pow, one_mul]
    rw [hpow]

private noncomputable def zeta5 : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma zeta5_pow5 : zeta5 ^ 5 = 1 := by
  unfold zeta5
  rw [← Complex.exp_nat_mul]
  push_cast
  rw [show (5 : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I by ring]
  exact Complex.exp_two_pi_mul_I

private lemma zeta5_pow10 : zeta5 ^ 10 = 1 := by
  rw [show (10 : ℕ) = 5 * 2 by rfl, pow_mul, zeta5_pow5, one_pow]

private lemma zeta5_pow_eq_one_iff (m : ℕ) : zeta5 ^ m = 1 ↔ 5 ∣ m := by
  constructor
  · intro hm
    unfold zeta5 at hm
    rw [← Complex.exp_nat_mul] at hm
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hm
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact_mod_cast Real.pi_ne_zero
    have hdiv : (m : ℂ) / 5 = (n : ℂ) := by
      apply mul_right_cancel₀ h2pi
      calc ((m : ℂ) / 5) * (2 * Real.pi * Complex.I)
          = (m : ℂ) * (2 * Real.pi * Complex.I / 5) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have hmn : (m : ℤ) = 5 * n := by
      have hc : ((m : ℤ) : ℂ) = ((5 * n : ℤ) : ℂ) := by
        push_cast
        linear_combination 5 * hdiv
      exact Int.cast_injective hc
    refine ⟨n.natAbs, ?_⟩
    omega
  · rintro ⟨t, rfl⟩
    rw [pow_mul, zeta5_pow5, one_pow]

private lemma sum5_of_pow5_ne_one {c : ℂ} (hc5 : c ^ 5 = 1) (hc1 : c ≠ 1) :
    1 + c + c ^ 2 + c ^ 3 + c ^ 4 = 0 := by
  have hmul : (c - 1) * (1 + c + c ^ 2 + c ^ 3 + c ^ 4) = 0 := by
    calc (c - 1) * (1 + c + c ^ 2 + c ^ 3 + c ^ 4) = c ^ 5 - 1 := by ring
      _ = 0 := by rw [hc5, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc1)

private lemma prod5_three_term {R : Type*} [CommRing R] {ω : R}
    (hω5 : ω ^ 5 = 1) (hω_sum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0) (C A B : R) :
    ∏ j : Fin 5, (C - ω ^ (j : ℕ) * A + ω ^ (4 * (j : ℕ)) * B) =
      C ^ 5 - A ^ 5 + B ^ 5 + 5 * C ^ 3 * A * B + 5 * C * A ^ 2 * B ^ 2 := by
  rw [Fin.prod_univ_five]
  have h6 : ω ^ 6 = ω := by
    calc ω ^ 6 = ω ^ 5 * ω := by ring
      _ = ω := by rw [hω5, one_mul]
  have h7 : ω ^ 7 = ω ^ 2 := by
    calc ω ^ 7 = ω ^ 5 * ω ^ 2 := by ring
      _ = ω ^ 2 := by rw [hω5, one_mul]
  have h8 : ω ^ 8 = ω ^ 3 := by
    calc ω ^ 8 = ω ^ 5 * ω ^ 3 := by ring
      _ = ω ^ 3 := by rw [hω5, one_mul]
  have h12 : ω ^ 12 = ω ^ 2 := by
    calc ω ^ 12 = (ω ^ 5) ^ 2 * ω ^ 2 := by ring
      _ = ω ^ 2 := by rw [hω5]; ring
  have h16 : ω ^ 16 = ω := by
    calc ω ^ 16 = (ω ^ 5) ^ 3 * ω := by ring
      _ = ω := by rw [hω5]; ring
  set u1 : R := ω + ω ^ 4
  set u2 : R := ω ^ 2 + ω ^ 3
  have hu_sum : u1 + u2 = -1 := by dsimp only [u1, u2]; linear_combination hω_sum
  have hu_prod : u1 * u2 = -1 := by
    calc u1 * u2 = ω ^ 3 + ω ^ 4 + ω ^ 6 + ω ^ 7 := by dsimp only [u1, u2]; ring
      _ = ω ^ 3 + ω ^ 4 + ω + ω ^ 2 := by rw [h6, h7]
      _ = -1 := by linear_combination hω_sum
  have hu_sq : u1 ^ 2 + u2 ^ 2 = 3 := by
    calc u1 ^ 2 + u2 ^ 2 = (u1 + u2) ^ 2 - 2 * (u1 * u2) := by ring
      _ = (-1) ^ 2 - 2 * (-1) := by rw [hu_sum, hu_prod]
      _ = 3 := by norm_num
  have hp14 : (C - ω ^ 1 * A + ω ^ (4 * 1) * B) * (C - ω ^ 4 * A + ω ^ (4 * 4) * B) =
      (C ^ 2 + A ^ 2 + B ^ 2) + u1 * (C * (B - A)) - u2 * (A * B) := by
    calc (C - ω ^ 1 * A + ω ^ (4 * 1) * B) * (C - ω ^ 4 * A + ω ^ (4 * 4) * B)
        = (C - ω * A + ω ^ 4 * B) * (C - ω ^ 4 * A + ω * B) := by
          rw [pow_one, mul_one, show 4 * 4 = 16 by rfl, h16]
      _ = C ^ 2 + ω ^ 5 * A ^ 2 + ω ^ 5 * B ^ 2 + (ω + ω ^ 4) * (C * (B - A)) -
            (ω ^ 2 + ω ^ 8) * (A * B) := by ring
      _ = (C ^ 2 + A ^ 2 + B ^ 2) + u1 * (C * (B - A)) - u2 * (A * B) := by
          rw [hω5, h8]; dsimp only [u1, u2]; ring
  have hp23 : (C - ω ^ 2 * A + ω ^ (4 * 2) * B) * (C - ω ^ 3 * A + ω ^ (4 * 3) * B) =
      (C ^ 2 + A ^ 2 + B ^ 2) + u2 * (C * (B - A)) - u1 * (A * B) := by
    calc (C - ω ^ 2 * A + ω ^ (4 * 2) * B) * (C - ω ^ 3 * A + ω ^ (4 * 3) * B)
        = (C - ω ^ 2 * A + ω ^ 3 * B) * (C - ω ^ 3 * A + ω ^ 2 * B) := by
          rw [show 4 * 2 = 8 by rfl, show 4 * 3 = 12 by rfl, h8, h12]
      _ = C ^ 2 + ω ^ 5 * A ^ 2 + ω ^ 5 * B ^ 2 + (ω ^ 2 + ω ^ 3) * (C * (B - A)) -
            (ω ^ 4 + ω ^ 6) * (A * B) := by ring
      _ = (C ^ 2 + A ^ 2 + B ^ 2) + u2 * (C * (B - A)) - u1 * (A * B) := by
          rw [hω5, h6]; dsimp only [u1, u2]; ring
  set P : R := C ^ 2 + A ^ 2 + B ^ 2
  set Q : R := C * (B - A)
  have hmid : (P + u1 * Q - u2 * (A * B)) * (P + u2 * Q - u1 * (A * B)) =
      P ^ 2 - P * Q + P * (A * B) - Q ^ 2 - 3 * Q * (A * B) - (A * B) ^ 2 := by
    calc (P + u1 * Q - u2 * (A * B)) * (P + u2 * Q - u1 * (A * B))
        = P ^ 2 + (u1 + u2) * P * Q - (u1 + u2) * P * (A * B) + (u1 * u2) * Q ^ 2 -
            (u1 ^ 2 + u2 ^ 2) * Q * (A * B) + (u1 * u2) * (A * B) ^ 2 := by ring
      _ = P ^ 2 - P * Q + P * (A * B) - Q ^ 2 - 3 * Q * (A * B) - (A * B) ^ 2 := by
          rw [hu_sum, hu_prod, hu_sq]; ring
  have h0 : C - ω ^ 0 * A + ω ^ (4 * 0) * B = C - A + B := by simp
  calc (C - ω ^ 0 * A + ω ^ (4 * 0) * B) *
        (C - ω ^ 1 * A + ω ^ (4 * 1) * B) * (C - ω ^ 2 * A + ω ^ (4 * 2) * B) *
        (C - ω ^ 3 * A + ω ^ (4 * 3) * B) * (C - ω ^ 4 * A + ω ^ (4 * 4) * B)
      = (C - A + B) *
          (((C - ω ^ 1 * A + ω ^ (4 * 1) * B) * (C - ω ^ 4 * A + ω ^ (4 * 4) * B)) *
            ((C - ω ^ 2 * A + ω ^ (4 * 2) * B) * (C - ω ^ 3 * A + ω ^ (4 * 3) * B))) := by
        rw [h0]; ring
    _ = (C - A + B) * ((P + u1 * Q - u2 * (A * B)) * (P + u2 * Q - u1 * (A * B))) := by
        rw [hp14, hp23]
    _ = (C - A + B) * (P ^ 2 - P * Q + P * (A * B) - Q ^ 2 - 3 * Q * (A * B) - (A * B) ^ 2) := by
        rw [hmid]
    _ = C ^ 5 - A ^ 5 + B ^ 5 + 5 * C ^ 3 * A * B + 5 * C * A ^ 2 * B ^ 2 := by
        dsimp only [P, Q]; ring

private lemma prod5_one_sub {R : Type*} [CommRing R] {ω : R}
    (hω5 : ω ^ 5 = 1) (hω_sum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0) (T : R) :
    ∏ j : Fin 5, (1 - ω ^ (j : ℕ) * T) = 1 - T ^ 5 := by
  have h := prod5_three_term hω5 hω_sum 1 T 0
  simpa using h

private lemma prod5_scale_fProd {s N K : ℕ} (hs0 : 0 < s) (hs5 : ¬ 5 ∣ s) (hK : N + 1 ≤ K) :
    AgreeUpTo N
      ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd s (5 * K)))) * q2c (fProd (25 * s) K))
      (q2c (fProd (5 * s) K) ^ 6) := by
  have hsplit : Finset.Icc 1 (5 * K) =
      (Finset.Icc 1 (5 * K)).filter (fun m => 5 ∣ m) ∪
      (Finset.Icc 1 (5 * K)).filter (fun m => ¬ 5 ∣ m) := by
    ext m; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj : Disjoint ((Finset.Icc 1 (5 * K)).filter (fun m => 5 ∣ m))
      ((Finset.Icc 1 (5 * K)).filter (fun m => ¬ 5 ∣ m)) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    exact (Finset.mem_filter.mp hm2).2 (Finset.mem_filter.mp hm1).2
  have hf_eq : ∀ j : Fin 5,
      scale (zeta5 ^ (j : ℕ)) (q2c (fProd s (5 * K))) =
        q2c (fProd (5 * s) K) *
        ∏ m ∈ (Finset.Icc 1 (5 * K)).filter (fun m => ¬ 5 ∣ m),
          (1 - PowerSeries.C (zeta5 ^ (s * m * (j : ℕ))) * (PowerSeries.X : PowerSeries ℂ) ^ (s * m)) := by
    intro j
    unfold fProd
    rw [map_prod, map_prod, hsplit, Finset.prod_union hdisj]
    congr 1
    · rw [map_prod]
      refine Finset.prod_bij (fun m _ => m / 5) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Icc.mp hm'.1
        have hm5 := hm'.2
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_of_le_mul (by linarith)⟩
      · intro m1 hm1 m2 hm2 heq
        have h1 := (Finset.mem_filter.mp hm1).2
        have h2 := (Finset.mem_filter.mp hm2).2
        omega
      · intro r hr
        have hrI := Finset.mem_Icc.mp hr
        refine ⟨5 * r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
          by omega⟩
      · intro m hm
        have hm5 := (Finset.mem_filter.mp hm).2
        have hm_eq : m = 5 * (m / 5) := by omega
        have h5 : 5 ∣ s * m := dvd_mul_of_dvd_right hm5 s
        have hz : (zeta5 ^ (j : ℕ)) ^ (s * m) = 1 := by
          rw [← pow_mul, mul_comm (j : ℕ) (s * m), pow_mul, (zeta5_pow_eq_one_iff (s * m)).mpr h5,
            one_pow]
        have hLq : q2c (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * m)) =
            1 - (PowerSeries.X : PowerSeries ℂ) ^ (s * m) := by
          simp only [map_sub, map_one, map_pow, q2c_X]
        have hL : scale (zeta5 ^ (j : ℕ)) (1 - (PowerSeries.X : PowerSeries ℂ) ^ (s * m)) =
            1 - (PowerSeries.X : PowerSeries ℂ) ^ (s * m) := by
          rw [map_sub, map_one, scale_X_pow, hz, map_one, one_mul]
        have hR : q2c (1 - (PowerSeries.X : PowerSeries ℚ) ^ (5 * s * (m / 5))) =
            1 - (PowerSeries.X : PowerSeries ℂ) ^ (5 * s * (m / 5)) := by
          simp only [map_sub, map_one, map_pow, q2c_X]
        have hexp : s * m = 5 * s * (m / 5) := by
          calc s * m = s * (5 * (m / 5)) := congrArg (s * ·) hm_eq
            _ = 5 * s * (m / 5) := by ring
        rw [hLq, hL, hR, hexp]
    · refine Finset.prod_congr (by ext m; simp only [Finset.mem_filter, Finset.mem_union]; tauto)
        fun m _ => ?_
      have hLq : q2c (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * m)) =
          1 - (PowerSeries.X : PowerSeries ℂ) ^ (s * m) := by
        simp only [map_sub, map_one, map_pow, q2c_X]
      rw [hLq, map_sub, map_one, scale_X_pow]
      congr 2
      rw [← pow_mul, mul_comm (j : ℕ) (s * m)]
  have hprod_all :
      (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd s (5 * K)))) * q2c (fProd (25 * s) K) =
      q2c (fProd (5 * s) K) ^ 5 * q2c (fProd (5 * s) (5 * K)) := by
    simp_rw [hf_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_comm]
    have hnon5 : (∏ m ∈ (Finset.Icc 1 (5 * K)).filter (fun m => ¬ 5 ∣ m),
        ∏ j : Fin 5, (1 - PowerSeries.C (zeta5 ^ (s * m * (j : ℕ))) *
          (PowerSeries.X : PowerSeries ℂ) ^ (s * m))) =
        ∏ m ∈ (Finset.Icc 1 (5 * K)).filter (fun m => ¬ 5 ∣ m),
          (1 - (PowerSeries.X : PowerSeries ℂ) ^ (5 * s * m)) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm5 := (Finset.mem_filter.mp hm).2
      have hsm5 : ¬ 5 ∣ s * m := fun hd => by
        rcases Nat.Prime.dvd_mul Nat.prime_five |>.mp hd with h1 | h2
        · exact hs5 h1
        · exact hm5 h2
      have hη5 : (PowerSeries.C (zeta5 ^ (s * m)) : PowerSeries ℂ) ^ 5 = 1 := by
        rw [← map_pow, ← pow_mul, mul_comm (s * m) 5,
          (zeta5_pow_eq_one_iff _).mpr (dvd_mul_right 5 _), map_one]
      have hη_sum : 1 + PowerSeries.C (zeta5 ^ (s * m)) + PowerSeries.C (zeta5 ^ (s * m)) ^ 2 +
          PowerSeries.C (zeta5 ^ (s * m)) ^ 3 + PowerSeries.C (zeta5 ^ (s * m)) ^ 4 = 0 := by
        have hsumC : 1 + zeta5 ^ (s * m) + (zeta5 ^ (s * m)) ^ 2 +
            (zeta5 ^ (s * m)) ^ 3 + (zeta5 ^ (s * m)) ^ 4 = 0 := by
          refine sum5_of_pow5_ne_one ?_ ?_
          · rw [← pow_mul, mul_comm (s * m) 5, (zeta5_pow_eq_one_iff _).mpr (dvd_mul_right 5 _)]
          · intro h; rw [zeta5_pow_eq_one_iff] at h; exact hsm5 h
        rw [← map_one PowerSeries.C, ← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add,
          ← map_add, ← map_add, hsumC, map_zero]
      have h5 := prod5_one_sub hη5 hη_sum ((PowerSeries.X : PowerSeries ℂ) ^ (s * m))
      have hpow : ∀ j : Fin 5, PowerSeries.C (zeta5 ^ (s * m * (j : ℕ))) =
          PowerSeries.C (zeta5 ^ (s * m)) ^ (j : ℕ) := fun j => by
        rw [← map_pow, ← pow_mul]
      simp_rw [hpow]
      rw [h5, ← pow_mul, show s * m * 5 = 5 * s * m by ring]
    rw [hnon5, mul_assoc]
    congr 1
    have hf25 : q2c (fProd (25 * s) K) =
        ∏ m ∈ (Finset.Icc 1 (5 * K)).filter (fun m => 5 ∣ m),
          (1 - (PowerSeries.X : PowerSeries ℂ) ^ (5 * s * m)) := by
      unfold fProd
      rw [map_prod]
      symm
      refine Finset.prod_bij (fun m _ => m / 5) ?_ ?_ ?_ ?_
      · intro m hm
        have hm' := Finset.mem_filter.mp hm
        have hmI := Finset.mem_Icc.mp hm'.1
        have hm5 := hm'.2
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.div_le_of_le_mul (by linarith)⟩
      · intro m1 hm1 m2 hm2 heq
        have h1 := (Finset.mem_filter.mp hm1).2
        have h2 := (Finset.mem_filter.mp hm2).2
        omega
      · intro r hr
        have hrI := Finset.mem_Icc.mp hr
        refine ⟨5 * r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩,
          by omega⟩
      · intro m hm
        have hm5 := (Finset.mem_filter.mp hm).2
        have hm_eq : m = 5 * (m / 5) := by omega
        rw [map_sub, map_one, map_pow, q2c_X]
        congr 2
        calc 5 * s * m = 5 * s * (5 * (m / 5)) := by conv_lhs => rw [hm_eq]
          _ = 25 * s * (m / 5) := by ring
    rw [hf25, mul_comm, ← Finset.prod_union hdisj, ← hsplit]
    unfold fProd
    rw [map_prod]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [map_sub, map_one, map_pow, q2c_X]
  rw [hprod_all]
  have hmono := agree_q2c (agree_fProd_mono (s := 5 * s) (by positivity) hK (by omega : K ≤ 5 * K))
  have hm := agree_mul_left (q2c (fProd (5 * s) K) ^ 5) (agree_symm hmono)
  have h_eq : q2c (fProd (5 * s) K) ^ 5 * q2c (fProd (5 * s) K) = q2c (fProd (5 * s) K) ^ 6 := by ring
  rwa [h_eq] at hm

private lemma agree_prod5_phiNeg2 {N K : ℕ} (hK : 2 * N + 2 ≤ K) :
    AgreeUpTo N
      ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
        q2c (i2q (phiNeg 50 K)))
      (q2c (i2q (phiNeg 10 K)) ^ 6) := by
  have hK1 : N + 1 ≤ K := by omega
  have h5K : 2 * N + 2 ≤ 5 * K := by omega
  have hpf2 := agree_q2c (agree_phiNeg_fProd' (s := 2) (by omega) h5K)
  have hpf50 := agree_q2c (agree_phiNeg_fProd' (s := 50) (by omega) hK)
  have hpf10 := agree_q2c (agree_phiNeg_fProd' (s := 10) (by omega) hK)
  simp only [map_mul, map_pow] at hpf2 hpf50 hpf10
  have hsc : ∀ j : Fin 5,
      AgreeUpTo N
        (scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K)))) *
          scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K))))
        (scale (zeta5 ^ (j : ℕ)) (q2c (fProd 2 (5 * K))) ^ 2) := fun j => by
    have h := agree_scale (zeta5 ^ (j : ℕ)) hpf2
    simpa [map_mul, map_pow] using h
  have hprod : AgreeUpTo N
      ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
        (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K)))))
      ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 2 (5 * K)))) ^ 2) := by
    have hp : ∀ s : Finset (Fin 5),
        AgreeUpTo N
          ((∏ j ∈ s, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
            (∏ j ∈ s, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K)))))
          ((∏ j ∈ s, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 2 (5 * K)))) ^ 2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [agree_refl]
      | insert j u hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj, mul_pow]
        have h1 := agree_mul (hsc j) ih
        have hL : scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K)))) *
            scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K))) *
            ((∏ i ∈ u, scale (zeta5 ^ (i : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
              (∏ i ∈ u, scale (zeta5 ^ (i : ℕ)) (q2c (fProd 4 (5 * K))))) =
            (scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K)))) *
              ∏ i ∈ u, scale (zeta5 ^ (i : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
            (scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K))) *
              ∏ i ∈ u, scale (zeta5 ^ (i : ℕ)) (q2c (fProd 4 (5 * K)))) := by ring
        rwa [hL] at h1
    exact hp Finset.univ
  have hmul50 := agree_mul hprod hpf50
  have hf2 := prod5_scale_fProd (s := 2) (by omega) (by decide) hK1
  have hf4 := prod5_scale_fProd (s := 4) (by omega) (by decide) hK1
  have hRHS : AgreeUpTo N
      ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 2 (5 * K)))) ^ 2 *
        q2c (fProd 50 K) ^ 2)
      (q2c (fProd 10 K) ^ 12) := by
    have hp := agree_pow 2 hf2
    have hL : ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 2 (5 * K)))) *
          q2c (fProd (25 * 2) K)) ^ 2 =
        (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 2 (5 * K)))) ^ 2 *
          q2c (fProd 50 K) ^ 2 := by
      have : 25 * 2 = 50 := rfl
      rw [this, mul_pow]
    have hR : (q2c (fProd (5 * 2) K) ^ 6) ^ 2 = q2c (fProd 10 K) ^ 12 := by
      have : 5 * 2 = 10 := rfl
      rw [this, ← pow_mul]
    rwa [hL, hR] at hp
  have hf10 := agree_pow 6 hpf10
  have h10_12 : (q2c (fProd 10 K) ^ 2) ^ 6 = q2c (fProd 10 K) ^ 12 := by ring
  rw [mul_pow, h10_12] at hf10
  have hLHS2 : AgreeUpTo N
      (q2c (fProd 20 K) ^ 6 *
        ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
          q2c (i2q (phiNeg 50 K))))
      (q2c (fProd 20 K) ^ 6 * (q2c (i2q (phiNeg 10 K)) ^ 6)) := by
    have hA : AgreeUpTo N
        ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
          q2c (i2q (phiNeg 50 K)) *
          ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K)))) * q2c (fProd 100 K)))
        (q2c (fProd 10 K) ^ 12) := by
      have hL : (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
          (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K)))) *
          (q2c (i2q (phiNeg 50 K)) * q2c (fProd 100 K)) =
          (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
            q2c (i2q (phiNeg 50 K)) *
            ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K)))) * q2c (fProd 100 K)) := by
        ring
      have h_all := agree_trans hmul50 hRHS
      rwa [hL] at h_all
    have hf4' : AgreeUpTo N
        ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (fProd 4 (5 * K)))) * q2c (fProd 100 K))
        (q2c (fProd 20 K) ^ 6) := by
      rw [show (25 * 4 : ℕ) = 100 from rfl, show (5 * 4 : ℕ) = 20 from rfl] at hf4
      exact hf4
    have hB := agree_trans (agree_symm (agree_mul_left _ hf4')) hA
    have hC := agree_trans hB (agree_symm hf10)
    have hL1 : (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
        q2c (i2q (phiNeg 50 K)) * q2c (fProd 20 K) ^ 6 =
        q2c (fProd 20 K) ^ 6 *
        ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 (5 * K))))) *
          q2c (i2q (phiNeg 50 K))) := by ring
    have hR1 : q2c (i2q (phiNeg 10 K)) ^ 6 * q2c (fProd 20 K) ^ 6 =
        q2c (fProd 20 K) ^ 6 * q2c (i2q (phiNeg 10 K)) ^ 6 := by ring
    rwa [hL1, hR1] at hC
  have hu20 : PowerSeries.coeff 0 (q2c (fProd 20 K) ^ 6) ≠ 0 := by
    have hz : PowerSeries.coeff 0 (q2c (fProd 20 K)) = 1 := by
      rw [q2c_coeff, coeff_zero_fProd 20 K (by decide), Rat.cast_one]
    have hp : ∀ m : ℕ, PowerSeries.coeff 0 (q2c (fProd 20 K) ^ m) = 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, coeff_zero_mul', ih, hz, mul_one]
    rw [hp 6]
    exact one_ne_zero
  exact agree_cancel_unit hu20 hLHS2

private abbrev mainK (N : ℕ) : ℕ := 5 * (2 * N + 40)

private lemma agree_main_q2 (N : ℕ) :
    AgreeUpTo N
      ((i2q (R 10 (mainK N)) ^ 2 * i2q (Rinv 20 (mainK N)) -
          i2q (R 20 (mainK N)) * i2q (Rinv 10 (mainK N)) ^ 2 + 1) *
        i2q (phiNeg 50 (mainK N)) ^ 2)
      (i2q (phiNeg 10 (mainK N)) ^ 2) := by
  set K : ℕ := mainK N
  set M : ℕ := 2 * N + 40
  have hKM : K = 5 * M := rfl
  set N2 : ℕ := N + 8
  set N1 : ℕ := N2 + 10
  have hK_mod : 5 * (N1 + 11) ≤ K := by omega
  have h5M_split : 5 * (N1 + 1) ≤ K := by omega
  have h2M_50 : 2 * N1 + 2 ≤ M := by omega
  set phi50 : PowerSeries ℚ := i2q (phiNeg 50 K)
  set phi10 : PowerSeries ℚ := i2q (phiNeg 10 M)
  set u : PowerSeries ℚ := uSer K
  set v : PowerSeries ℚ := vSer K
  set t : PowerSeries ℚ := u * v ^ 2
  have h50_mono : AgreeUpTo N1 (i2q (phiNeg 50 M)) phi50 :=
    agree_i2q (agree_phiNeg_mono (by omega) (by omega) (by omega))
  have h10_mono : AgreeUpTo N1 phi10 (i2q (phiNeg 10 K)) :=
    agree_i2q (agree_phiNeg_mono (by omega) (by omega) (by omega))
  have hprod5 : AgreeUpTo N1
      ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 K)))) * q2c phi50)
      (q2c (i2q (phiNeg 10 K)) ^ 6) := by
    have hp := agree_prod5_phiNeg2 h2M_50
    have hL := agree_mul_left (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 K))))
      (agree_q2c h50_mono)
    have hR := agree_pow 6 (agree_q2c h10_mono)
    rw [← hKM] at hp
    exact agree_trans (agree_symm hL) (agree_trans hp hR)
  have hspl := agree_phi2_split h5M_split
  have hA := agree_phi2A_mul_u hK_mod
  have hB := agree_phi2B (by omega : 5 * (N1 + 5) ≤ K)
  have hj_eq : ∀ j : Fin 5,
      AgreeUpTo N1
        (q2c u * scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 K))))
        (q2c phi50 * (q2c u - PowerSeries.C ((zeta5 ^ 2) ^ (j : ℕ)) * q2c (u ^ 2 + v) +
          PowerSeries.C ((zeta5 ^ 2) ^ (4 * (j : ℕ))) * q2c (u * v * (u ^ 2 + v)))) := by
    intro j
    have h1 := agree_scale (zeta5 ^ (j : ℕ)) (agree_q2c hspl)
    have hz10 : (zeta5 ^ (j : ℕ)) ^ 10 = 1 := by
      rw [← pow_mul, mul_comm (j : ℕ) 10, pow_mul, zeta5_pow10, one_pow]
    have h0' := scale_zeta_of_supportedMod10 hz10 (supportedMod10_phi50 K)
    have hA' := scale_zeta_of_supportedMod10 hz10 (supportedMod10_phi2A K)
    have hB' := scale_zeta_of_supportedMod10 hz10 (supportedMod10_phi2B K)
    simp only [map_add, map_sub] at h1
    rw [h0', hA', hB'] at h1
    have hpow0 : (zeta5 ^ (j : ℕ)) ^ 0 = 1 := pow_zero _
    have hpow2 : (zeta5 ^ (j : ℕ)) ^ 2 = (zeta5 ^ 2) ^ (j : ℕ) := by
      rw [← pow_mul, mul_comm (j : ℕ) 2, pow_mul]
    have hpow8 : (zeta5 ^ (j : ℕ)) ^ 8 = (zeta5 ^ 2) ^ (4 * (j : ℕ)) := by
      rw [← pow_mul, ← pow_mul, mul_comm (j : ℕ) 8, show 2 * (4 * (j : ℕ)) = 8 * (j : ℕ) by ring]
    rw [hpow0, map_one, one_mul, hpow2, hpow8] at h1
    have h2 := agree_mul_left (q2c u) h1
    have hA_c := agree_mul_left (PowerSeries.C ((zeta5 ^ 2) ^ (j : ℕ))) (agree_q2c hA)
    have hB_c := agree_mul_left (PowerSeries.C ((zeta5 ^ 2) ^ (4 * (j : ℕ))) * q2c u) (agree_q2c hB)
    have hcomb := agree_add (agree_sub (agree_refl (q2c u * q2c phi50)) hA_c) hB_c
    have hL_eq : q2c u * (q2c phi50 - PowerSeries.C ((zeta5 ^ 2) ^ (j : ℕ)) * q2c (phi2A K) +
        PowerSeries.C ((zeta5 ^ 2) ^ (4 * (j : ℕ))) * q2c (phi2B K)) =
        q2c u * q2c phi50 - PowerSeries.C ((zeta5 ^ 2) ^ (j : ℕ)) * q2c (phi2A K * u) +
        PowerSeries.C ((zeta5 ^ 2) ^ (4 * (j : ℕ))) * q2c u * q2c (phi2B K) := by
      simp only [map_mul]; ring
    have hR_eq : q2c u * q2c phi50 -
        PowerSeries.C ((zeta5 ^ 2) ^ (j : ℕ)) * q2c (phi50 * (u ^ 2 + v)) +
        PowerSeries.C ((zeta5 ^ 2) ^ (4 * (j : ℕ))) * q2c u * q2c (phi50 * v * (u ^ 2 + v)) =
        q2c phi50 * (q2c u - PowerSeries.C ((zeta5 ^ 2) ^ (j : ℕ)) * q2c (u ^ 2 + v) +
          PowerSeries.C ((zeta5 ^ 2) ^ (4 * (j : ℕ))) * q2c (u * v * (u ^ 2 + v))) := by
      simp only [map_mul]; ring
    rw [← hL_eq] at hcomb
    rw [hR_eq] at hcomb
    exact agree_trans h2 hcomb
  have h5_LHS : AgreeUpTo N1
      (q2c u ^ 5 * (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 K)))))
      (q2c phi50 ^ 5 * ∏ j : Fin 5,
        (q2c u - PowerSeries.C ((zeta5 ^ 2) ^ (j : ℕ)) * q2c (u ^ 2 + v) +
          PowerSeries.C ((zeta5 ^ 2) ^ (4 * (j : ℕ))) * q2c (u * v * (u ^ 2 + v)))) := by
    have hp : ∀ s : Finset (Fin 5),
        AgreeUpTo N1
          (∏ j ∈ s, (q2c u * scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 K)))))
          (∏ j ∈ s, (q2c phi50 * (q2c u - PowerSeries.C ((zeta5 ^ 2) ^ (j : ℕ)) * q2c (u ^ 2 + v) +
            PowerSeries.C ((zeta5 ^ 2) ^ (4 * (j : ℕ))) * q2c (u * v * (u ^ 2 + v))))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [agree_refl]
      | insert j w hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj]
        exact agree_mul (hj_eq j) ih
    have hpf := hp Finset.univ
    simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hpf
    exact hpf
  have hω5 : (PowerSeries.C (zeta5 ^ 2) : PowerSeries ℂ) ^ 5 = 1 := by
    rw [← map_pow, ← pow_mul, show 2 * 5 = 10 by rfl,
      (zeta5_pow_eq_one_iff 10).mpr (by decide), map_one]
  have hω_sum : 1 + PowerSeries.C (zeta5 ^ 2) + PowerSeries.C (zeta5 ^ 2) ^ 2 +
      PowerSeries.C (zeta5 ^ 2) ^ 3 + PowerSeries.C (zeta5 ^ 2) ^ 4 = 0 := by
    have hz : 1 + zeta5 ^ 2 + (zeta5 ^ 2) ^ 2 + (zeta5 ^ 2) ^ 3 + (zeta5 ^ 2) ^ 4 = 0 := by
      refine sum5_of_pow5_ne_one ?_ ?_
      · rw [← pow_mul, (zeta5_pow_eq_one_iff _).mpr (by decide)]
      · intro h; rw [zeta5_pow_eq_one_iff] at h; revert h; decide
    rw [← map_one PowerSeries.C, ← map_pow, ← map_pow, ← map_pow, ← map_add, ← map_add,
      ← map_add, ← map_add, hz, map_zero]
  have h3t := prod5_three_term hω5 hω_sum (q2c u) (q2c (u ^ 2 + v)) (q2c (u * v * (u ^ 2 + v)))
  have h3t_q :
      q2c u ^ 5 - q2c (u ^ 2 + v) ^ 5 + q2c (u * v * (u ^ 2 + v)) ^ 5 +
        5 * q2c u ^ 3 * q2c (u ^ 2 + v) * q2c (u * v * (u ^ 2 + v)) +
        5 * q2c u * q2c (u ^ 2 + v) ^ 2 * q2c (u * v * (u ^ 2 + v)) ^ 2 =
      q2c (u ^ 5 - (u ^ 2 + v) ^ 5 + (u * v * (u ^ 2 + v)) ^ 5 +
        5 * u ^ 3 * (u ^ 2 + v) * (u * v * (u ^ 2 + v)) +
        5 * u * (u ^ 2 + v) ^ 2 * (u * v * (u ^ 2 + v)) ^ 2) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
  have hCpow : ∀ k : ℕ, PowerSeries.C ((zeta5 ^ 2) ^ k) = PowerSeries.C (zeta5 ^ 2) ^ k :=
    fun k => map_pow PowerSeries.C (zeta5 ^ 2) k
  simp_rw [hCpow] at h5_LHS
  rw [h3t, h3t_q] at h5_LHS
  have hm_deg2 := agree_mod_eq_deg2 h5M_split
  change AgreeUpTo N1 (v - u ^ 2) (u * v ^ 2 * (v + u ^ 2)) at hm_deg2
  have hv1t : AgreeUpTo N1 (v * (1 - t)) (u ^ 2 * (1 + t)) := by
    have hL : v * (1 - t) - u ^ 2 * (1 + t) = (v - u ^ 2) - t * (v + u ^ 2) := by
      dsimp only [t]; ring
    have hz : AgreeUpTo N1 (v * (1 - t) - u ^ 2 * (1 + t)) 0 := by
      rw [hL]
      have hd := agree_sub hm_deg2 (agree_refl (t * (v + u ^ 2)))
      simpa [sub_self, t] using hd
    have ha := agree_add hz (agree_refl (u ^ 2 * (1 + t)))
    simpa using ha
  have h1t5_agree : AgreeUpTo N1
      (q2c (1 - t) ^ 5 * (q2c (u ^ 5 - (u ^ 2 + v) ^ 5 + (u * v * (u ^ 2 + v)) ^ 5 +
        5 * u ^ 3 * (u ^ 2 + v) * (u * v * (u ^ 2 + v)) +
        5 * u * (u ^ 2 + v) ^ 2 * (u * v * (u ^ 2 + v)) ^ 2) * q2c (1 - t ^ 2) ^ 3))
      (q2c (1 - t) ^ 5 * (q2c u ^ 5 * q2c (1 - 4 * t - t ^ 2) ^ 3)) := by
    have hA_q : AgreeUpTo N1 ((1 - t) * (u ^ 2 + v)) (2 * u ^ 2) := by
      have heq1 : (1 - t) * (u ^ 2 + v) = u ^ 2 * (1 - t) + v * (1 - t) := by ring
      have heq2 : 2 * u ^ 2 = u ^ 2 * (1 - t) + u ^ 2 * (1 + t) := by ring
      rw [heq1, heq2]
      exact agree_add (agree_refl _) hv1t
    have hB_q : AgreeUpTo N1 ((1 - t) * (u * v * (u ^ 2 + v))) (2 * u ^ 3 * v) := by
      have heq1 : (1 - t) * (u * v * (u ^ 2 + v)) = u * v * ((1 - t) * (u ^ 2 + v)) := by ring
      have heq2 : 2 * u ^ 3 * v = u * v * (2 * u ^ 2) := by ring
      rw [heq1, heq2]
      exact agree_mul_left _ hA_q
    have huv_q : AgreeUpTo N1 (u ^ 3 * v * (1 + t)) (t * (1 - t)) := by
      have heq1 : u ^ 3 * v * (1 + t) = u * v * (u ^ 2 * (1 + t)) := by ring
      have heq2 : t * (1 - t) = u * v * (v * (1 - t)) := by dsimp only [t]; ring
      rw [heq1, heq2]
      exact agree_mul_left _ (agree_symm hv1t)
    have hu5_q : AgreeUpTo N1 (u ^ 5 * (1 + t) ^ 2) (t * (1 - t) ^ 2) := by
      have heq1 : u ^ 5 * (1 + t) ^ 2 = u * (u ^ 2 * (1 + t)) ^ 2 := by ring
      have heq2 : t * (1 - t) ^ 2 = u * (v * (1 - t)) ^ 2 := by dsimp only [t]; ring
      rw [heq1, heq2]
      exact agree_mul_left _ (agree_pow 2 (agree_symm hv1t))
    have h10_q : AgreeUpTo N1 (u ^ 10 * v ^ 5 * (1 + t) ^ 3) (t ^ 4 * (1 - t) ^ 3) := by
      have heq1 : u ^ 10 * v ^ 5 * (1 + t) ^ 3 =
          t ^ 2 * (u ^ 3 * v * (1 + t)) * (u ^ 5 * (1 + t) ^ 2) := by
        dsimp only [t]; ring
      have heq2 : t ^ 4 * (1 - t) ^ 3 = t ^ 2 * (t * (1 - t)) * (t * (1 - t) ^ 2) := by ring
      rw [heq1, heq2]
      exact agree_mul (agree_mul_left (t ^ 2) huv_q) hu5_q
    have h5p : AgreeUpTo N1
        ((1 - t) ^ 5 * (u ^ 5 - (u ^ 2 + v) ^ 5 + (u * v * (u ^ 2 + v)) ^ 5 +
          5 * u ^ 3 * (u ^ 2 + v) * (u * v * (u ^ 2 + v)) +
          5 * u * (u ^ 2 + v) ^ 2 * (u * v * (u ^ 2 + v)) ^ 2))
        (u ^ 5 * ((1 - t) ^ 5 - 32 * u ^ 5 + 32 * u ^ 10 * v ^ 5 + 20 * u ^ 3 * v * (1 - t) ^ 3 +
          80 * u ^ 6 * v ^ 2 * (1 - t))) := by
      set A0 := u ^ 2 + v
      set B0 := u * v * (u ^ 2 + v)
      have hL : (1 - t) ^ 5 * (u ^ 5 - A0 ^ 5 + B0 ^ 5 + 5 * u ^ 3 * A0 * B0 +
          5 * u * A0 ^ 2 * B0 ^ 2) =
          (u * (1 - t)) ^ 5 - ((1 - t) * A0) ^ 5 + ((1 - t) * B0) ^ 5 +
          5 * (u * (1 - t)) ^ 3 * ((1 - t) * A0) * ((1 - t) * B0) +
          5 * (u * (1 - t)) * ((1 - t) * A0) ^ 2 * ((1 - t) * B0) ^ 2 := by ring
      have hR : u ^ 5 * ((1 - t) ^ 5 - 32 * u ^ 5 + 32 * u ^ 10 * v ^ 5 +
          20 * u ^ 3 * v * (1 - t) ^ 3 + 80 * u ^ 6 * v ^ 2 * (1 - t)) =
          (u * (1 - t)) ^ 5 - (2 * u ^ 2) ^ 5 + (2 * u ^ 3 * v) ^ 5 +
          5 * (u * (1 - t)) ^ 3 * (2 * u ^ 2) * (2 * u ^ 3 * v) +
          5 * (u * (1 - t)) * (2 * u ^ 2) ^ 2 * (2 * u ^ 3 * v) ^ 2 := by ring
      rw [hL, hR]
      refine agree_add (agree_add (agree_add (agree_sub (agree_refl _) (agree_pow 5 hA_q))
        (agree_pow 5 hB_q)) (agree_mul (agree_mul_left _ hA_q) hB_q))
        (agree_mul (agree_mul_left _ (agree_pow 2 hA_q)) (agree_pow 2 hB_q))
    have hred_q : AgreeUpTo N1
        ((1 + t) ^ 3 * ((1 - t) ^ 5 - 32 * u ^ 5 + 32 * u ^ 10 * v ^ 5 +
          20 * u ^ 3 * v * (1 - t) ^ 3 + 80 * u ^ 6 * v ^ 2 * (1 - t)))
        ((1 - t) ^ 2 * (1 - 4 * t - t ^ 2) ^ 3) := by
      have hL : (1 + t) ^ 3 * ((1 - t) ^ 5 - 32 * u ^ 5 + 32 * u ^ 10 * v ^ 5 +
          20 * u ^ 3 * v * (1 - t) ^ 3 + 80 * u ^ 6 * v ^ 2 * (1 - t)) =
          (1 - t) ^ 5 * (1 + t) ^ 3 - 32 * (1 + t) * (u ^ 5 * (1 + t) ^ 2) +
          32 * (u ^ 10 * v ^ 5 * (1 + t) ^ 3) +
          20 * (1 - t) ^ 3 * (1 + t) ^ 2 * (u ^ 3 * v * (1 + t)) +
          80 * t * (1 - t) * (1 + t) * (u ^ 5 * (1 + t) ^ 2) := by
        dsimp only [t]; ring
      have hR : (1 - t) ^ 2 * (1 - 4 * t - t ^ 2) ^ 3 =
          (1 - t) ^ 5 * (1 + t) ^ 3 - 32 * (1 + t) * (t * (1 - t) ^ 2) +
          32 * (t ^ 4 * (1 - t) ^ 3) +
          20 * (1 - t) ^ 3 * (1 + t) ^ 2 * (t * (1 - t)) +
          80 * t * (1 - t) * (1 + t) * (t * (1 - t) ^ 2) := by ring
      rw [hL, hR]
      exact agree_add (agree_add (agree_add (agree_sub (agree_refl _) (agree_mul_left _ hu5_q))
        (agree_mul_left _ h10_q)) (agree_mul_left _ huv_q)) (agree_mul_left _ hu5_q)
    have hq : AgreeUpTo N1
        ((1 - t) ^ 5 * ((u ^ 5 - (u ^ 2 + v) ^ 5 + (u * v * (u ^ 2 + v)) ^ 5 +
          5 * u ^ 3 * (u ^ 2 + v) * (u * v * (u ^ 2 + v)) +
          5 * u * (u ^ 2 + v) ^ 2 * (u * v * (u ^ 2 + v)) ^ 2) * (1 - t ^ 2) ^ 3))
        ((1 - t) ^ 5 * (u ^ 5 * (1 - 4 * t - t ^ 2) ^ 3)) := by
      have hL1 : (1 - t) ^ 5 * ((u ^ 5 - (u ^ 2 + v) ^ 5 + (u * v * (u ^ 2 + v)) ^ 5 +
          5 * u ^ 3 * (u ^ 2 + v) * (u * v * (u ^ 2 + v)) +
          5 * u * (u ^ 2 + v) ^ 2 * (u * v * (u ^ 2 + v)) ^ 2) * (1 - t ^ 2) ^ 3) =
          (1 - t) ^ 3 * (1 + t) ^ 3 *
          ((1 - t) ^ 5 * (u ^ 5 - (u ^ 2 + v) ^ 5 + (u * v * (u ^ 2 + v)) ^ 5 +
            5 * u ^ 3 * (u ^ 2 + v) * (u * v * (u ^ 2 + v)) +
            5 * u * (u ^ 2 + v) ^ 2 * (u * v * (u ^ 2 + v)) ^ 2)) := by ring
      have hR1 : (1 - t) ^ 5 * (u ^ 5 * (1 - 4 * t - t ^ 2) ^ 3) =
          u ^ 5 * (1 - t) ^ 3 * ((1 - t) ^ 2 * (1 - 4 * t - t ^ 2) ^ 3) := by ring
      have hM1 : (1 - t) ^ 3 * (1 + t) ^ 3 *
          (u ^ 5 * ((1 - t) ^ 5 - 32 * u ^ 5 + 32 * u ^ 10 * v ^ 5 + 20 * u ^ 3 * v * (1 - t) ^ 3 +
            80 * u ^ 6 * v ^ 2 * (1 - t))) =
          u ^ 5 * (1 - t) ^ 3 *
          ((1 + t) ^ 3 * ((1 - t) ^ 5 - 32 * u ^ 5 + 32 * u ^ 10 * v ^ 5 +
            20 * u ^ 3 * v * (1 - t) ^ 3 + 80 * u ^ 6 * v ^ 2 * (1 - t))) := by ring
      rw [hL1, hR1]
      exact agree_trans (agree_mul_left _ h5p) (by rw [hM1]; exact agree_mul_left _ hred_q)
    simpa [map_pow, map_mul] using agree_q2c hq
  have ht0 : PowerSeries.coeff 0 t = 0 := by
    dsimp only [t, u, uSer]
    rw [mul_assoc, coeff_zero_mul', PowerSeries.coeff_X_pow, if_neg (by decide), zero_mul]
  have hu_1t : PowerSeries.coeff 0 (q2c (1 - t) ^ 5) ≠ 0 := by
    have h1t0 : PowerSeries.coeff 0 (q2c (1 - t)) = 1 := by
      rw [q2c_coeff, map_sub, PowerSeries.coeff_one, if_pos rfl, ht0, sub_zero, Rat.cast_one]
    have hp : ∀ m : ℕ, PowerSeries.coeff 0 (q2c (1 - t) ^ m) = 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, coeff_zero_mul', ih, h1t0, mul_one]
    rw [hp 5]
    exact one_ne_zero
  have hpoly_c := agree_cancel_unit hu_1t h1t5_agree
  have h_cube_u : AgreeUpTo N1
      (q2c u ^ 5 * (q2c phi50 ^ 6 * q2c (1 - 4 * t - t ^ 2) ^ 3))
      (q2c u ^ 5 * (q2c (i2q (phiNeg 10 K)) ^ 6 * q2c (1 - t ^ 2) ^ 3)) := by
    have h1 := agree_mul_right (q2c phi50 * q2c (1 - t ^ 2) ^ 3) h5_LHS
    have h2 := agree_mul_left (q2c u ^ 5 * q2c (1 - t ^ 2) ^ 3) hprod5
    have h3 := agree_mul_left (q2c phi50 ^ 6) hpoly_c
    have hL_12 : q2c phi50 ^ 5 * q2c (u ^ 5 - (u ^ 2 + v) ^ 5 + (u * v * (u ^ 2 + v)) ^ 5 +
        5 * u ^ 3 * (u ^ 2 + v) * (u * v * (u ^ 2 + v)) +
        5 * u * (u ^ 2 + v) ^ 2 * (u * v * (u ^ 2 + v)) ^ 2) * (q2c phi50 * q2c (1 - t ^ 2) ^ 3) =
        q2c phi50 ^ 6 * (q2c (u ^ 5 - (u ^ 2 + v) ^ 5 + (u * v * (u ^ 2 + v)) ^ 5 +
        5 * u ^ 3 * (u ^ 2 + v) * (u * v * (u ^ 2 + v)) +
        5 * u * (u ^ 2 + v) ^ 2 * (u * v * (u ^ 2 + v)) ^ 2) * q2c (1 - t ^ 2) ^ 3) := by ring
    have hL_1 : q2c u ^ 5 * (∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 K)))) *
        (q2c phi50 * q2c (1 - t ^ 2) ^ 3) =
        q2c u ^ 5 * q2c (1 - t ^ 2) ^ 3 *
        ((∏ j : Fin 5, scale (zeta5 ^ (j : ℕ)) (q2c (i2q (phiNeg 2 K)))) * q2c phi50) := by ring
    have hR_2 : q2c u ^ 5 * q2c (1 - t ^ 2) ^ 3 * q2c (i2q (phiNeg 10 K)) ^ 6 =
        q2c u ^ 5 * (q2c (i2q (phiNeg 10 K)) ^ 6 * q2c (1 - t ^ 2) ^ 3) := by ring
    have hR_3 : q2c phi50 ^ 6 * (q2c u ^ 5 * q2c (1 - 4 * t - t ^ 2) ^ 3) =
        q2c u ^ 5 * (q2c phi50 ^ 6 * q2c (1 - 4 * t - t ^ 2) ^ 3) := by ring
    rw [hL_1] at h1
    rw [hL_12] at h1
    rw [hR_2] at h2
    rw [hR_3] at h3
    exact agree_trans (agree_symm h3) (agree_trans (agree_symm h1) h2)
  simp only [← map_pow, ← map_mul] at h_cube_u
  have h_cube_q := agree_of_q2c h_cube_u
  have hX10 : AgreeUpTo (N2 + 10)
      ((PowerSeries.X : PowerSeries ℚ) ^ 10 * (i2q (R 10 K) ^ 5 * (phi50 ^ 6 * (1 - 4 * t - t ^ 2) ^ 3)))
      ((PowerSeries.X : PowerSeries ℚ) ^ 10 *
        (i2q (R 10 K) ^ 5 * (i2q (phiNeg 10 K) ^ 6 * (1 - t ^ 2) ^ 3))) := by
    have hL : (PowerSeries.X : PowerSeries ℚ) ^ 10 * (i2q (R 10 K) ^ 5 * (phi50 ^ 6 * (1 - 4 * t - t ^ 2) ^ 3)) =
        u ^ 5 * (phi50 ^ 6 * (1 - 4 * t - t ^ 2) ^ 3) := by
      dsimp only [u, uSer]; ring
    have hR : (PowerSeries.X : PowerSeries ℚ) ^ 10 *
        (i2q (R 10 K) ^ 5 * (i2q (phiNeg 10 K) ^ 6 * (1 - t ^ 2) ^ 3)) =
        u ^ 5 * (i2q (phiNeg 10 K) ^ 6 * (1 - t ^ 2) ^ 3) := by
      dsimp only [u, uSer]; ring
    rw [hL, hR, ← map_pow (i2q : PowerSeries ℤ →+* PowerSeries ℚ) (phiNeg 10 K) 6]
    exact h_cube_q
  have hX10_c := agree_X_pow_mul_cancel hX10
  have hR10_0 : PowerSeries.coeff 0 (i2q (R 10 K)) = 1 := by
    have : i2q (R 10 K) * Bprod 10 K = Aprod 10 K := i2q_R_mul_Bprod (by omega)
    have h0 := congrArg (PowerSeries.coeff 0) this
    rw [coeff_zero_mul', coeff_zero_Bprod _ _ (by omega), coeff_zero_Aprod _ _ (by omega)] at h0
    linarith
  have hR20_0 : PowerSeries.coeff 0 (i2q (R 20 K)) = 1 := by
    have : i2q (R 20 K) * Bprod 20 K = Aprod 20 K := i2q_R_mul_Bprod (by omega)
    have h0 := congrArg (PowerSeries.coeff 0) this
    rw [coeff_zero_mul', coeff_zero_Bprod _ _ (by omega), coeff_zero_Aprod _ _ (by omega)] at h0
    linarith
  have huR10 : PowerSeries.coeff 0 (i2q (R 10 K) ^ 5) ≠ 0 := by
    have hp : ∀ m : ℕ, PowerSeries.coeff 0 (i2q (R 10 K) ^ m) = 1 := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, coeff_zero_mul', ih, hR10_0, mul_one]
    rw [hp 5]; norm_num
  have hcube := agree_cancel_unit huR10 hX10_c
  have hcube' : AgreeUpTo N2 ((phi50 ^ 2 * (1 - 4 * t - t ^ 2)) ^ 3)
      ((i2q (phiNeg 10 K) ^ 2 * (1 - t ^ 2)) ^ 3) := by
    have hL : (phi50 ^ 2 * (1 - 4 * t - t ^ 2)) ^ 3 = phi50 ^ 6 * (1 - 4 * t - t ^ 2) ^ 3 := by ring
    have hR : (i2q (phiNeg 10 K) ^ 2 * (1 - t ^ 2)) ^ 3 =
        i2q (phiNeg 10 K) ^ 6 * (1 - t ^ 2) ^ 3 := by ring
    rw [hL, hR]
    exact hcube
  have hP0 : PowerSeries.coeff 0 (phi50 ^ 2 * (1 - 4 * t - t ^ 2)) = 1 := by
    rw [coeff_zero_mul', sq, coeff_zero_mul', show phi50 = i2q (phiNeg 50 K) from rfl,
      coeff_zero_phiNeg _ _ (by omega), map_sub, map_sub, PowerSeries.coeff_one, if_pos rfl,
      show (4 : PowerSeries ℚ) = PowerSeries.C 4 from rfl, PowerSeries.coeff_C_mul, ht0,
      sq, coeff_zero_mul', ht0]
    norm_num
  have hQ0 : PowerSeries.coeff 0 (i2q (phiNeg 10 K) ^ 2 * (1 - t ^ 2)) = 1 := by
    rw [coeff_zero_mul', sq, coeff_zero_mul', coeff_zero_phiNeg _ _ (by omega),
      map_sub, PowerSeries.coeff_one, if_pos rfl, sq, coeff_zero_mul', ht0]
    norm_num
  have hlin := agree_cube_root hP0 hQ0 hcube'
  have hR10_inv : i2q (R 10 K) * i2q (Rinv 10 K) = 1 := by
    rw [← map_mul, R_mul_Rinv (by omega), map_one]
  have hR20_inv : i2q (R 20 K) * i2q (Rinv 20 K) = 1 := by
    rw [← map_mul, R_mul_Rinv (by omega), map_one]
  have hu2v_rel : AgreeUpTo N2
      (u ^ 2 * v * ((i2q (R 10 K) ^ 2 * i2q (Rinv 20 K) - i2q (R 20 K) * i2q (Rinv 10 K) ^ 2 + 1) *
        (1 - t ^ 2)))
      (u ^ 2 * v * (1 - 4 * t - t ^ 2)) := by
    have hL1 : u ^ 2 * v * ((i2q (R 10 K) ^ 2 * i2q (Rinv 20 K) -
        i2q (R 20 K) * i2q (Rinv 10 K) ^ 2 + 1) * (1 - t ^ 2)) =
        (u ^ 4 - v ^ 2 + u ^ 2 * v) * (1 - t ^ 2) := by
      have h1 : u ^ 2 * v * (i2q (R 10 K) ^ 2 * i2q (Rinv 20 K)) = u ^ 4 := by
        calc u ^ 2 * v * (i2q (R 10 K) ^ 2 * i2q (Rinv 20 K))
            = (PowerSeries.X : PowerSeries ℚ) ^ 8 * i2q (R 10 K) ^ 4 *
                (i2q (R 20 K) * i2q (Rinv 20 K)) := by dsimp only [u, v, uSer, vSer]; ring
          _ = u ^ 4 := by rw [hR20_inv, mul_one]; dsimp only [u, uSer]; ring
      have h2 : u ^ 2 * v * (i2q (R 20 K) * i2q (Rinv 10 K) ^ 2) = v ^ 2 := by
        calc u ^ 2 * v * (i2q (R 20 K) * i2q (Rinv 10 K) ^ 2)
            = (PowerSeries.X : PowerSeries ℚ) ^ 8 * i2q (R 20 K) ^ 2 *
                (i2q (R 10 K) * i2q (Rinv 10 K)) ^ 2 := by dsimp only [u, v, uSer, vSer]; ring
          _ = v ^ 2 := by rw [hR10_inv, one_pow, mul_one]; dsimp only [v, vSer]; ring
      calc u ^ 2 * v * ((i2q (R 10 K) ^ 2 * i2q (Rinv 20 K) -
              i2q (R 20 K) * i2q (Rinv 10 K) ^ 2 + 1) * (1 - t ^ 2))
          = (u ^ 2 * v * (i2q (R 10 K) ^ 2 * i2q (Rinv 20 K)) -
              u ^ 2 * v * (i2q (R 20 K) * i2q (Rinv 10 K) ^ 2) + u ^ 2 * v) * (1 - t ^ 2) := by ring
        _ = (u ^ 4 - v ^ 2 + u ^ 2 * v) * (1 - t ^ 2) := by rw [h1, h2]
    have hL2 : (u ^ 4 - v ^ 2 + u ^ 2 * v) * (1 - t ^ 2) =
        u ^ 2 * (1 - t) * (u ^ 2 * (1 + t)) - v * (1 + t) * (v * (1 - t)) + u ^ 2 * v * (1 - t ^ 2) := by
      ring
    have hR2 : u ^ 2 * v * (1 - 4 * t - t ^ 2) =
        u ^ 2 * (1 - t) * (v * (1 - t)) - v * (1 + t) * (u ^ 2 * (1 + t)) + u ^ 2 * v * (1 - t ^ 2) := by
      ring
    rw [hL1, hL2, hR2]
    have hv1t' := agree_mono (by omega : N2 ≤ N1) hv1t
    exact agree_add (agree_sub (agree_mul_left _ (agree_symm hv1t')) (agree_mul_left _ hv1t'))
      (agree_refl _)
  have hX8 : AgreeUpTo (N + 8)
      ((PowerSeries.X : PowerSeries ℚ) ^ 8 * (i2q (R 10 K) ^ 2 * i2q (R 20 K) * (1 - t ^ 2) *
        ((i2q (R 10 K) ^ 2 * i2q (Rinv 20 K) - i2q (R 20 K) * i2q (Rinv 10 K) ^ 2 + 1) * phi50 ^ 2)))
      ((PowerSeries.X : PowerSeries ℚ) ^ 8 * (i2q (R 10 K) ^ 2 * i2q (R 20 K) * (1 - t ^ 2) *
        (i2q (phiNeg 10 K) ^ 2))) := by
    have h1 := agree_mul_left (phi50 ^ 2) hu2v_rel
    have h2 := agree_mul_left (u ^ 2 * v) hlin
    have hL : (PowerSeries.X : PowerSeries ℚ) ^ 8 * (i2q (R 10 K) ^ 2 * i2q (R 20 K) * (1 - t ^ 2) *
        ((i2q (R 10 K) ^ 2 * i2q (Rinv 20 K) - i2q (R 20 K) * i2q (Rinv 10 K) ^ 2 + 1) * phi50 ^ 2)) =
        phi50 ^ 2 * (u ^ 2 * v * ((i2q (R 10 K) ^ 2 * i2q (Rinv 20 K) -
          i2q (R 20 K) * i2q (Rinv 10 K) ^ 2 + 1) * (1 - t ^ 2))) := by
      dsimp only [u, v, uSer, vSer]; ring
    have hM : phi50 ^ 2 * (u ^ 2 * v * (1 - 4 * t - t ^ 2)) =
        u ^ 2 * v * (phi50 ^ 2 * (1 - 4 * t - t ^ 2)) := by ring
    have hR : (PowerSeries.X : PowerSeries ℚ) ^ 8 * (i2q (R 10 K) ^ 2 * i2q (R 20 K) * (1 - t ^ 2) *
        i2q (phiNeg 10 K) ^ 2) =
        u ^ 2 * v * (i2q (phiNeg 10 K) ^ 2 * (1 - t ^ 2)) := by
      dsimp only [u, v, uSer, vSer]; ring
    rw [hL, hR]
    exact agree_trans h1 (by rw [hM]; exact h2)
  have hX8_c := agree_X_pow_mul_cancel hX8
  have hu_unit : PowerSeries.coeff 0 (i2q (R 10 K) ^ 2 * i2q (R 20 K) * (1 - t ^ 2)) ≠ 0 := by
    rw [coeff_zero_mul', coeff_zero_mul', sq, coeff_zero_mul', hR10_0, hR20_0,
      map_sub, PowerSeries.coeff_one, if_pos rfl, sq, coeff_zero_mul', ht0]
    norm_num
  exact agree_cancel_unit hu_unit hX8_c

private lemma agree_main_q (n : ℕ) :
    AgreeUpTo n
      ((R 1 (n + 1) ^ 2 * Rinv 2 (n + 1) - R 2 (n + 1) * Rinv 1 (n + 1) ^ 2 + 1) *
        phiNeg 5 (n + 1) ^ 2)
      (phiNeg 1 (n + 1) ^ 2) := by
  have hK : n + 1 ≤ mainK (10 * n) := by dsimp only [mainK]; omega
  have hR1 : AgreeUpTo (10 * n) (i2q (R 10 (n + 1))) (i2q (R 10 (mainK (10 * n)))) := by
    have h := agree_i2q (agree_substPow (by omega : 0 < 10)
      (agree_R_mono (by omega : 0 < 1) (le_refl (n + 1)) hK))
    rwa [substPow_R (by omega), substPow_R (by omega), mul_one] at h
  have hR2 : AgreeUpTo (10 * n) (i2q (R 20 (n + 1))) (i2q (R 20 (mainK (10 * n)))) := by
    have h := agree_i2q (agree_substPow (by omega : 0 < 10)
      (agree_R_mono (by omega : 0 < 2) (le_refl (n + 1)) hK))
    rw [substPow_R (by omega), substPow_R (by omega)] at h
    exact h
  have hRi1 : AgreeUpTo (10 * n) (i2q (Rinv 10 (n + 1))) (i2q (Rinv 10 (mainK (10 * n)))) := by
    have h := agree_i2q (agree_substPow (by omega : 0 < 10)
      (agree_Rinv_mono (by omega : 0 < 1) (le_refl (n + 1)) hK))
    rwa [substPow_Rinv (by omega), substPow_Rinv (by omega), mul_one] at h
  have hRi2 : AgreeUpTo (10 * n) (i2q (Rinv 20 (n + 1))) (i2q (Rinv 20 (mainK (10 * n)))) := by
    have h := agree_i2q (agree_substPow (by omega : 0 < 10)
      (agree_Rinv_mono (by omega : 0 < 2) (le_refl (n + 1)) hK))
    rw [substPow_Rinv (by omega), substPow_Rinv (by omega)] at h
    exact h
  have hp1 : AgreeUpTo (10 * n) (i2q (phiNeg 10 (n + 1))) (i2q (phiNeg 10 (mainK (10 * n)))) := by
    have h := agree_i2q (agree_substPow (by omega : 0 < 10)
      (agree_phiNeg_mono (by omega : 0 < 1) (le_refl (n + 1)) hK))
    rwa [substPow_phiNeg (by omega), substPow_phiNeg (by omega), mul_one] at h
  have hp5 : AgreeUpTo (10 * n) (i2q (phiNeg 50 (n + 1))) (i2q (phiNeg 50 (mainK (10 * n)))) := by
    have h := agree_i2q (agree_substPow (by omega : 0 < 10)
      (agree_phiNeg_mono (by omega : 0 < 5) (le_refl (n + 1)) hK))
    rw [substPow_phiNeg (by omega), substPow_phiNeg (by omega)] at h
    exact h
  have hL_diff := agree_sub (agree_mul (agree_pow 2 hR1) hRi2) (agree_mul hR2 (agree_pow 2 hRi1))
  have hL := agree_mul (agree_add hL_diff (agree_refl 1)) (agree_pow 2 hp5)
  have hR := agree_pow 2 hp1
  have h10 := agree_trans hL (agree_trans (agree_main_q2 (10 * n)) (agree_symm hR))
  have h_sub_LHS :
      substPow (by omega : 0 < 10) (i2q ((R 1 (n + 1) ^ 2 * Rinv 2 (n + 1) -
        R 2 (n + 1) * Rinv 1 (n + 1) ^ 2 + 1) * phiNeg 5 (n + 1) ^ 2)) =
      (i2q (R 10 (n + 1)) ^ 2 * i2q (Rinv 20 (n + 1)) -
        i2q (R 20 (n + 1)) * i2q (Rinv 10 (n + 1)) ^ 2 + 1) * i2q (phiNeg 50 (n + 1)) ^ 2 := by
    rw [substPow_i2q (by omega : 0 < 10)]
    simp only [map_mul, map_add, map_sub, map_pow, map_one, substPow_R, substPow_Rinv, substPow_phiNeg]
  have h_sub_RHS :
      substPow (by omega : 0 < 10) (i2q (phiNeg 1 (n + 1) ^ 2)) = i2q (phiNeg 10 (n + 1)) ^ 2 := by
    rw [substPow_i2q (by omega : 0 < 10)]
    simp only [map_pow, substPow_phiNeg]
  rw [← h_sub_LHS, ← h_sub_RHS] at h10
  intro m hm
  have hm10 := h10 (10 * m) (by omega)
  rw [substPow_coeff, substPow_coeff, if_pos (dvd_mul_right 10 m), if_pos (dvd_mul_right 10 m),
    Nat.mul_div_cancel_left m (by omega), i2q_coeff, i2q_coeff] at hm10
  exact Int.cast_injective hm10

end OMA.P_oeis_a285349

theorem OMA.solution : type_of% @OMA.S_oeis_a285349.main := by
  intro n hn
  open OMA.S_oeis_a285349 OMA.P_oeis_a285349 in
  have h5_0 : PowerSeries.constantCoeff (phiNeg 5 (n + 1)) = (1 : ℤ) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    unfold phiNeg
    rw [map_add, PowerSeries.coeff_one, if_pos rfl,
      show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl, PowerSeries.coeff_C_mul, map_sum]
    have hs : ∑ k ∈ Finset.Icc 1 (n + 1),
        PowerSeries.coeff 0 ((-1 : PowerSeries ℤ) ^ k * PowerSeries.X ^ (5 * k ^ 2)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hk1 := (Finset.mem_Icc.mp hk).1
      have hpos : 0 < 5 * k ^ 2 := by positivity
      rw [mul_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
    rw [hs, mul_zero, add_zero]
  set inv5 : PowerSeries ℤ := PowerSeries.invOfUnit (phiNeg 5 (n + 1)) 1
  have hmul5 : phiNeg 5 (n + 1) * inv5 = 1 :=
    PowerSeries.mul_invOfUnit (phiNeg 5 (n + 1)) 1 h5_0
  have h_id := agree_mul_right (inv5 ^ 2) (agree_main_q n)
  have hL : (R 1 (n + 1) ^ 2 * Rinv 2 (n + 1) - R 2 (n + 1) * Rinv 1 (n + 1) ^ 2 + 1) *
      phiNeg 5 (n + 1) ^ 2 * inv5 ^ 2 =
      R 1 (n + 1) ^ 2 * Rinv 2 (n + 1) - R 2 (n + 1) * Rinv 1 (n + 1) ^ 2 + 1 := by
    calc (R 1 (n + 1) ^ 2 * Rinv 2 (n + 1) - R 2 (n + 1) * Rinv 1 (n + 1) ^ 2 + 1) *
          phiNeg 5 (n + 1) ^ 2 * inv5 ^ 2
        = (R 1 (n + 1) ^ 2 * Rinv 2 (n + 1) - R 2 (n + 1) * Rinv 1 (n + 1) ^ 2 + 1) *
            (phiNeg 5 (n + 1) * inv5) ^ 2 := by ring
      _ = _ := by rw [hmul5, one_pow, mul_one]
  have hR : phiNeg 1 (n + 1) ^ 2 * inv5 ^ 2 = (phiNeg 1 (n + 1) * inv5) ^ 2 := by ring
  rw [hL, hR] at h_id
  have hn_coeff := h_id n (le_refl n)
  simp only [map_add, map_sub, PowerSeries.coeff_one, if_neg (Nat.ne_of_gt hn), add_zero] at hn_coeff
  unfold a285349 a138518 a285348
  linarith

