import OMAStatements.S_oeis_a285348

namespace OMA.P_oeis_a285348

open OMA.S_oeis_a285348
open PowerSeries

-- Part 1: AgreeUpTo, substPow, and basic power series utilities

private def AgreeUpTo (N : ℕ) (F G : PowerSeries ℚ) : Prop :=
  ∀ n : ℕ, n ≤ N → coeff n F = coeff n G

private lemma agree_refl {N : ℕ} (F : PowerSeries ℚ) : AgreeUpTo N F F :=
  fun _ _ => rfl

private lemma agree_symm {N : ℕ} {F G : PowerSeries ℚ} (h : AgreeUpTo N F G) :
    AgreeUpTo N G F :=
  fun n hn => (h n hn).symm

private lemma agree_trans {N : ℕ} {F G H : PowerSeries ℚ}
    (h1 : AgreeUpTo N F G) (h2 : AgreeUpTo N G H) : AgreeUpTo N F H :=
  fun n hn => (h1 n hn).trans (h2 n hn)

private lemma agree_mono {M N : ℕ} (hMN : M ≤ N) {F G : PowerSeries ℚ}
    (h : AgreeUpTo N F G) : AgreeUpTo M F G :=
  fun n hn => h n (le_trans hn hMN)

private lemma agree_mul_left {N : ℕ} (H : PowerSeries ℚ) {F G : PowerSeries ℚ}
    (h : AgreeUpTo N F G) : AgreeUpTo N (H * F) (H * G) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp2 : p.2 ≤ N :=
    le_trans (Finset.HasAntidiagonal.mem_antidiagonal.mp hp ▸ Nat.le_add_left p.2 p.1) hn
  rw [h p.2 hp2]

private lemma agree_mul_right {N : ℕ} (H : PowerSeries ℚ) {F G : PowerSeries ℚ}
    (h : AgreeUpTo N F G) : AgreeUpTo N (F * H) (G * H) := by
  rw [mul_comm F H, mul_comm G H]
  exact agree_mul_left H h

private lemma agree_mul {N : ℕ} {F1 G1 F2 G2 : PowerSeries ℚ}
    (h1 : AgreeUpTo N F1 G1) (h2 : AgreeUpTo N F2 G2) :
    AgreeUpTo N (F1 * F2) (G1 * G2) :=
  agree_trans (agree_mul_right F2 h1) (agree_mul_left G1 h2)

private lemma agree_prod_one {ι : Type*} {N : ℕ} (s : Finset ι) (g : ι → PowerSeries ℚ)
    (hg : ∀ i ∈ s, AgreeUpTo N (g i) 1) :
    AgreeUpTo N (∏ i ∈ s, g i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [agree_refl]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    simpa only [one_mul] using
      agree_mul (hg a (Finset.mem_insert_self a s))
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma eq_of_forall_agree {F G : PowerSeries ℚ} (h : ∀ N : ℕ, AgreeUpTo N F G) :
    F = G := by
  ext n
  exact h n n le_rfl

private lemma constantCoeff_one_sub_X_pow {d : ℕ} (hd : 0 < d) :
    constantCoeff (1 - (X : PowerSeries ℚ) ^ d) = 1 := by
  rw [map_sub, map_one, map_pow, constantCoeff_X, zero_pow (Nat.ne_of_gt hd), sub_zero]

private lemma isUnit_of_constantCoeff_one {F : PowerSeries ℚ} (hF : constantCoeff F = 1) :
    IsUnit F :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hF]; exact isUnit_one)

private lemma mul_inv_eq_one_of_cc1 {F : PowerSeries ℚ} (hF : constantCoeff F = 1) :
    F * F⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel F (by rw [hF]; exact one_ne_zero)

private lemma inv_mul_eq_one_of_cc1 {F : PowerSeries ℚ} (hF : constantCoeff F = 1) :
    F⁻¹ * F = 1 :=
  PowerSeries.inv_mul_cancel F (by rw [hF]; exact one_ne_zero)

private lemma inv_eq_of_mul_eq_one {F G : PowerSeries ℚ} (hF : constantCoeff F = 1)
    (hFG : F * G = 1) : F⁻¹ = G := by
  have h1 : F⁻¹ * (F * G) = F⁻¹ * 1 := congrArg (F⁻¹ * ·) hFG
  rw [← mul_assoc, inv_mul_eq_one_of_cc1 hF, one_mul, mul_one] at h1
  exact h1.symm

private lemma agree_one_sub_X_pow {N d : ℕ} (hd : N < d) :
    AgreeUpTo N (1 - (X : PowerSeries ℚ) ^ d) 1 := by
  intro n hn
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  have hne : n ≠ d := by omega
  simp [hne]

private lemma agree_prod_one_sub_high {ι : Type*} {N : ℕ} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, N < f i) :
    AgreeUpTo N (∏ i ∈ s, (1 - (X : PowerSeries ℚ) ^ f i)) 1 :=
  agree_prod_one s (fun i => 1 - (X : PowerSeries ℚ) ^ f i) fun i hi =>
    agree_one_sub_X_pow (hf i hi)

private lemma agree_inv {N : ℕ} {F G : PowerSeries ℚ}
    (hF : constantCoeff F = 1) (hG : constantCoeff G = 1) (h : AgreeUpTo N F G) :
    AgreeUpTo N F⁻¹ G⁻¹ := by
  have h1 := agree_mul_left G⁻¹ (agree_mul_right F⁻¹ h)
  rw [mul_inv_eq_one_of_cc1 hF, mul_one] at h1
  have h2 : AgreeUpTo N (G⁻¹ * (G * F⁻¹)) F⁻¹ := by
    rw [← mul_assoc, inv_mul_eq_one_of_cc1 hG, one_mul]
    exact agree_refl F⁻¹
  exact agree_symm (agree_trans h1 h2)

private lemma agree_split_inv {N : ℕ} {P Q : PowerSeries ℚ}
    (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1) (hQ1 : AgreeUpTo N Q 1) :
    AgreeUpTo N (P * Q)⁻¹ P⁻¹ := by
  have hPQ : constantCoeff (P * Q) = 1 := by rw [map_mul, hP, hQ, mul_one]
  refine agree_inv hPQ hP ?_
  simpa only [mul_one] using agree_mul_left P hQ1

-- Substitution F(q^k) as a RingHom for k > 0

private noncomputable def substFun (k : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then coeff (m / k) F else 0

private lemma coeff_substFun {k : ℕ} (F : PowerSeries ℚ) (m : ℕ) :
    coeff m (substFun k F) = if k ∣ m then coeff (m / k) F else 0 := by
  simp [substFun]

private lemma substFun_zero {k : ℕ} : substFun k 0 = 0 := by
  ext m
  simp [coeff_substFun]

private lemma substFun_one {k : ℕ} (hk : 0 < k) : substFun k 1 = 1 := by
  ext m
  rw [coeff_substFun, PowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_ne : m / k ≠ 0 ∨ ¬ k ∣ m := by
      by_cases hd : k ∣ m
      · left
        rcases hd with ⟨q, rfl⟩
        have hq : q ≠ 0 := fun h0 => hm (by simp [h0])
        rw [Nat.mul_div_cancel_left q hk]
        exact hq
      · right; exact hd
    rcases hm_ne with hdiv | hndvd
    · split_ifs <;> simp [hm, hdiv]
    · simp [hm, hndvd]

private lemma substFun_add {k : ℕ} (F G : PowerSeries ℚ) :
    substFun k (F + G) = substFun k F + substFun k G := by
  ext m
  simp only [coeff_substFun, map_add]
  split_ifs <;> simp

private lemma substFun_mul {k : ℕ} (hk : 0 < k) (F G : PowerSeries ℚ) :
    substFun k (F * G) = substFun k F * substFun k G := by
  ext m
  rw [coeff_substFun]
  by_cases hd : k ∣ m
  · rcases hd with ⟨q, rfl⟩
    rw [if_pos (dvd_mul_right k q), Nat.mul_div_cancel_left q hk,
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_of_injOn (fun p => (k * p.1, k * p.2)) ?_ ?_ ?_ ?_
    · intro p1 _ p2 _ heq
      simp only [Prod.mk.injEq] at heq
      ext <;> exact Nat.eq_of_mul_eq_mul_left hk (by tauto)
    · intro p hp
      simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hp ⊢
      calc k * p.1 + k * p.2 = k * (p.1 + p.2) := by ring
        _ = k * q := by rw [hp]
    · intro ab hab hnot
      simp only [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_image,
        not_exists, not_and] at hab hnot
      by_cases h1 : k ∣ ab.1
      · by_cases h2 : k ∣ ab.2
        · exfalso
          rcases h1 with ⟨a, ha⟩
          rcases h2 with ⟨b, hb⟩
          have hsum : a + b = q := by
            apply Nat.eq_of_mul_eq_mul_left hk
            calc k * (a + b) = k * a + k * b := by ring
              _ = ab.1 + ab.2 := by rw [← ha, ← hb]
              _ = k * q := hab
          exact hnot (a, b) hsum (by ext <;> simp [ha, hb])
        · simp [coeff_substFun, h2]
      · simp [coeff_substFun, h1]
    · intro p _
      simp only [coeff_substFun, dvd_mul_right, ↓reduceIte,
        Nat.mul_div_cancel_left _ hk]
  · rw [if_neg hd, PowerSeries.coeff_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : k ∣ p.1
    · have h2 : ¬ k ∣ p.2 := fun h2 => hd (by
        rcases h1 with ⟨a, ha⟩
        rcases h2 with ⟨b, hb⟩
        exact ⟨a + b, by rw [← hp', ha, hb]; ring⟩)
      simp [coeff_substFun, h2]
    · simp [coeff_substFun, h1]

private noncomputable def substPow (k : ℕ) (hk : 0 < k) : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun := substFun k
  map_one' := substFun_one hk
  map_mul' := substFun_mul hk
  map_zero' := substFun_zero
  map_add' := substFun_add

private lemma coeff_substPow {k : ℕ} (hk : 0 < k) (F : PowerSeries ℚ) (m : ℕ) :
    coeff m (substPow k hk F) = if k ∣ m then coeff (m / k) F else 0 :=
  coeff_substFun F m

private lemma coeff_mul_substPow {k : ℕ} (hk : 0 < k) (F : PowerSeries ℚ) (m : ℕ) :
    coeff (k * m) (substPow k hk F) = coeff m F := by
  rw [coeff_substPow hk, if_pos (dvd_mul_right k m), Nat.mul_div_cancel_left m hk]

private lemma substPow_injective {k : ℕ} (hk : 0 < k) {F G : PowerSeries ℚ}
    (h : substPow k hk F = substPow k hk G) : F = G := by
  ext m
  have hm := congrArg (coeff (k * m)) h
  rwa [coeff_mul_substPow hk, coeff_mul_substPow hk] at hm

private lemma substPow_X {k : ℕ} (hk : 0 < k) :
    substPow k hk (X : PowerSeries ℚ) = (X : PowerSeries ℚ) ^ k := by
  ext m
  rw [coeff_substPow hk, PowerSeries.coeff_X_pow]
  by_cases hm : m = k
  · subst hm; simp [Nat.div_self hk]
  · by_cases hd : k ∣ m
    · rcases hd with ⟨q, rfl⟩
      have hq : q ≠ 1 := fun h1 => hm (by simp [h1])
      rw [if_pos (dvd_mul_right k q), Nat.mul_div_cancel_left q hk, PowerSeries.coeff_X]
      simp [hm, hq]
    · simp [hm, hd]

private lemma substPow_one_sub_X_pow {k : ℕ} (hk : 0 < k) (d : ℕ) :
    substPow k hk (1 - (X : PowerSeries ℚ) ^ d) = 1 - (X : PowerSeries ℚ) ^ (k * d) := by
  rw [map_sub, map_one, map_pow, substPow_X hk, ← pow_mul]

private lemma substPow_comp {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (F : PowerSeries ℚ) :
    substPow a ha (substPow b hb F) = substPow (a * b) (Nat.mul_pos ha hb) F := by
  ext m
  rw [coeff_substPow ha, coeff_substPow (Nat.mul_pos ha hb)]
  by_cases ha_m : a ∣ m
  · rcases ha_m with ⟨q, rfl⟩
    rw [if_pos (dvd_mul_right a q), Nat.mul_div_cancel_left q ha, coeff_substPow hb]
    by_cases hb_q : b ∣ q
    · rcases hb_q with ⟨r, rfl⟩
      have hd : a * b ∣ a * (b * r) := ⟨r, by ring⟩
      rw [if_pos (dvd_mul_right b r), if_pos hd, Nat.mul_div_cancel_left r hb]
      have hdiv : a * (b * r) / (a * b) = r := by
        rw [← mul_assoc]
        exact Nat.mul_div_cancel_left r (Nat.mul_pos ha hb)
      rw [hdiv]
    · have hnd : ¬ a * b ∣ a * q := by
        rintro ⟨r, hr⟩
        exact hb_q ⟨r, Nat.eq_of_mul_eq_mul_left ha (by rw [hr]; ring)⟩
      rw [if_neg hb_q, if_neg hnd]
  · have hnd : ¬ a * b ∣ m := fun ⟨r, hr⟩ => ha_m ⟨b * r, by rw [hr]; ring⟩
    rw [if_neg ha_m, if_neg hnd]

private lemma substPow_comp_auto {a b : ℕ} {ha : 0 < a} {hb : 0 < b} (F : PowerSeries ℚ) :
    substPow a ha (substPow b hb F) = substPow (a * b) (Nat.mul_pos ha hb) F :=
  substPow_comp ha hb F

private lemma substPow_constantCoeff {k : ℕ} (hk : 0 < k) (F : PowerSeries ℚ) :
    constantCoeff (substPow k hk F) = constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_substPow hk, if_pos (dvd_zero k), Nat.zero_div]

private lemma substPow_inv {k : ℕ} (hk : 0 < k) {F : PowerSeries ℚ} (hF : constantCoeff F = 1) :
    substPow k hk F⁻¹ = (substPow k hk F)⁻¹ := by
  apply Eq.symm
  refine inv_eq_of_mul_eq_one ?_ ?_
  · rw [substPow_constantCoeff hk, hF]
  · rw [← map_mul, mul_inv_eq_one_of_cc1 hF, map_one]

-- Part 2: Infinite product definitions and identities for H, A, B, f

private noncomputable def fpart (N : ℕ) : PowerSeries ℚ :=
  ∏ k ∈ Finset.Icc 1 N, (1 - (X : PowerSeries ℚ) ^ k)

private noncomputable def f : PowerSeries ℚ :=
  PowerSeries.mk fun m => coeff m (fpart m)

private noncomputable def Apart (N : ℕ) : PowerSeries ℚ :=
  ∏ n ∈ Finset.range N,
    ((1 - (X : PowerSeries ℚ) ^ (5 * n + 1)) * (1 - (X : PowerSeries ℚ) ^ (5 * n + 4)) *
      (1 - (X : PowerSeries ℚ) ^ (5 * n + 5)))

private noncomputable def Aser : PowerSeries ℚ :=
  PowerSeries.mk fun m => coeff m (Apart (m + 1))

private noncomputable def Bpart (N : ℕ) : PowerSeries ℚ :=
  ∏ n ∈ Finset.range N,
    ((1 - (X : PowerSeries ℚ) ^ (5 * n + 2)) * (1 - (X : PowerSeries ℚ) ^ (5 * n + 3)) *
      (1 - (X : PowerSeries ℚ) ^ (5 * n + 5)))

private noncomputable def Bser : PowerSeries ℚ :=
  PowerSeries.mk fun m => coeff m (Bpart (m + 1))

private lemma constantCoeff_fpart (N : ℕ) : constantCoeff (fpart N) = 1 := by
  unfold fpart
  rw [map_prod]
  refine Finset.prod_eq_one fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  exact constantCoeff_one_sub_X_pow hk1

private lemma constantCoeff_f : constantCoeff f = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [f, fpart]

private lemma constantCoeff_Apart (N : ℕ) : constantCoeff (Apart N) = 1 := by
  unfold Apart
  rw [map_prod]
  refine Finset.prod_eq_one fun n _ => ?_
  rw [map_mul, map_mul, constantCoeff_one_sub_X_pow (by omega),
    constantCoeff_one_sub_X_pow (by omega), constantCoeff_one_sub_X_pow (by omega)]
  ring

private lemma constantCoeff_Aser : constantCoeff Aser = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  have h : coeff 0 Aser = coeff 0 (Apart 1) := by simp [Aser]
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_Apart]

private lemma constantCoeff_Bpart (N : ℕ) : constantCoeff (Bpart N) = 1 := by
  unfold Bpart
  rw [map_prod]
  refine Finset.prod_eq_one fun n _ => ?_
  rw [map_mul, map_mul, constantCoeff_one_sub_X_pow (by omega),
    constantCoeff_one_sub_X_pow (by omega), constantCoeff_one_sub_X_pow (by omega)]
  ring

private lemma constantCoeff_Bser : constantCoeff Bser = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  have h : coeff 0 Bser = coeff 0 (Bpart 1) := by simp [Bser]
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_Bpart]

private lemma constantCoeff_Hpart (N : ℕ) : constantCoeff (Hpart N) = 1 := by
  unfold Hpart
  rw [map_prod]
  refine Finset.prod_eq_one fun n _ => ?_
  have hden : constantCoeff ((1 - (X : PowerSeries ℚ) ^ (5 * n + 2)) *
      (1 - (X : PowerSeries ℚ) ^ (5 * n + 3))) = 1 := by
    rw [map_mul, constantCoeff_one_sub_X_pow (by omega),
      constantCoeff_one_sub_X_pow (by omega), one_mul]
  rw [map_mul, map_mul, constantCoeff_one_sub_X_pow (by omega),
    constantCoeff_one_sub_X_pow (by omega), PowerSeries.coeff_zero_eq_constantCoeff.symm]
  have hinv := congrArg constantCoeff (mul_inv_eq_one_of_cc1 hden)
  rw [map_mul, hden, one_mul, map_one] at hinv
  rw [PowerSeries.coeff_zero_eq_constantCoeff, hinv]
  ring

private lemma constantCoeff_H : constantCoeff H = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  have h : coeff 0 H = coeff 0 (Hpart 1) := by simp [H]
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_Hpart]

private lemma constantCoeff_H2 : constantCoeff H2 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  have h : coeff 0 H2 = coeff 0 H := by simp [H2]
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_H]

private lemma constantCoeff_phi : constantCoeff phi = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  simp [phi]

private lemma constantCoeff_phi5 : constantCoeff phi5 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff]
  have h : coeff 0 phi5 = coeff 0 phi := by simp [phi5]
  rw [h, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_phi]

private lemma H2_eq_substPow : H2 = substPow 2 (by omega) H := by
  ext m
  simp [H2, coeff_substPow]

private lemma phi5_eq_substPow : phi5 = substPow 5 (by omega) phi := by
  ext m
  simp [phi5, coeff_substPow]

private lemma fpart_split {N M : ℕ} (hNM : N ≤ M) :
    fpart M = fpart N * ∏ k ∈ Finset.Icc (N + 1) M, (1 - (X : PowerSeries ℚ) ^ k) := by
  unfold fpart
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) M := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma agree_f_fpart {N M : ℕ} (hNM : N ≤ M) : AgreeUpTo N f (fpart M) := by
  intro n hn
  have h1 : coeff n f = coeff n (fpart n) := by simp [f]
  rw [h1, fpart_split (le_trans hn hNM)]
  have htail : AgreeUpTo n (∏ k ∈ Finset.Icc (n + 1) M, (1 - (X : PowerSeries ℚ) ^ k)) 1 :=
    agree_prod_one_sub_high _ _ fun k hk => by
      have hk1 := (Finset.mem_Icc.mp hk).1
      omega
  simpa only [mul_one] using (agree_mul_left (fpart n) htail n le_rfl).symm

private lemma Apart_split {N M : ℕ} (hNM : N ≤ M) :
    Apart M = Apart N * ∏ n ∈ Finset.Ico N M,
      ((1 - (X : PowerSeries ℚ) ^ (5 * n + 1)) * (1 - (X : PowerSeries ℚ) ^ (5 * n + 4)) *
        (1 - (X : PowerSeries ℚ) ^ (5 * n + 5))) := by
  unfold Apart
  have hdisj : Disjoint (Finset.range N) (Finset.Ico N M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  have hunion : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma agree_Aser_Apart {N M : ℕ} (hNM : N + 1 ≤ M) : AgreeUpTo N Aser (Apart M) := by
  intro n hn
  have h1 : coeff n Aser = coeff n (Apart (n + 1)) := by simp [Aser]
  rw [h1, Apart_split (by omega : n + 1 ≤ M)]
  have htail : AgreeUpTo n (∏ k ∈ Finset.Ico (n + 1) M,
      ((1 - (X : PowerSeries ℚ) ^ (5 * k + 1)) * (1 - (X : PowerSeries ℚ) ^ (5 * k + 4)) *
        (1 - (X : PowerSeries ℚ) ^ (5 * k + 5)))) 1 := by
    have hfactor : ∀ k ∈ Finset.Ico (n + 1) M,
        AgreeUpTo n ((1 - (X : PowerSeries ℚ) ^ (5 * k + 1)) *
          (1 - (X : PowerSeries ℚ) ^ (5 * k + 4)) *
          (1 - (X : PowerSeries ℚ) ^ (5 * k + 5))) 1 := by
      intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have h1 := agree_one_sub_X_pow (N := n) (d := 5 * k + 1) (by omega)
      have h2 := agree_one_sub_X_pow (N := n) (d := 5 * k + 4) (by omega)
      have h3 := agree_one_sub_X_pow (N := n) (d := 5 * k + 5) (by omega)
      simpa only [one_mul] using agree_mul (agree_mul h1 h2) h3
    exact agree_prod_one _ _ hfactor
  simpa only [mul_one] using (agree_mul_left (Apart (n + 1)) htail n le_rfl).symm

private lemma Bpart_split {N M : ℕ} (hNM : N ≤ M) :
    Bpart M = Bpart N * ∏ n ∈ Finset.Ico N M,
      ((1 - (X : PowerSeries ℚ) ^ (5 * n + 2)) * (1 - (X : PowerSeries ℚ) ^ (5 * n + 3)) *
        (1 - (X : PowerSeries ℚ) ^ (5 * n + 5))) := by
  unfold Bpart
  have hdisj : Disjoint (Finset.range N) (Finset.Ico N M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  have hunion : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma agree_Bser_Bpart {N M : ℕ} (hNM : N + 1 ≤ M) : AgreeUpTo N Bser (Bpart M) := by
  intro n hn
  have h1 : coeff n Bser = coeff n (Bpart (n + 1)) := by simp [Bser]
  rw [h1, Bpart_split (by omega : n + 1 ≤ M)]
  have htail : AgreeUpTo n (∏ k ∈ Finset.Ico (n + 1) M,
      ((1 - (X : PowerSeries ℚ) ^ (5 * k + 2)) * (1 - (X : PowerSeries ℚ) ^ (5 * k + 3)) *
        (1 - (X : PowerSeries ℚ) ^ (5 * k + 5)))) 1 := by
    have hfactor : ∀ k ∈ Finset.Ico (n + 1) M,
        AgreeUpTo n ((1 - (X : PowerSeries ℚ) ^ (5 * k + 2)) *
          (1 - (X : PowerSeries ℚ) ^ (5 * k + 3)) *
          (1 - (X : PowerSeries ℚ) ^ (5 * k + 5))) 1 := by
      intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have h1 := agree_one_sub_X_pow (N := n) (d := 5 * k + 2) (by omega)
      have h2 := agree_one_sub_X_pow (N := n) (d := 5 * k + 3) (by omega)
      have h3 := agree_one_sub_X_pow (N := n) (d := 5 * k + 5) (by omega)
      simpa only [one_mul] using agree_mul (agree_mul h1 h2) h3
    exact agree_prod_one _ _ hfactor
  simpa only [mul_one] using (agree_mul_left (Bpart (n + 1)) htail n le_rfl).symm

private lemma Hpart_mul_Bpart (N : ℕ) : Hpart N * Bpart N = Apart N := by
  unfold Hpart Bpart Apart
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  set p23 : PowerSeries ℚ := (1 - (X : PowerSeries ℚ) ^ (5 * n + 2)) *
    (1 - (X : PowerSeries ℚ) ^ (5 * n + 3))
  have hp23_cc : constantCoeff p23 = 1 := by
    rw [map_mul, constantCoeff_one_sub_X_pow (by omega),
      constantCoeff_one_sub_X_pow (by omega), one_mul]
  calc (1 - X ^ (5 * n + 1)) * (1 - X ^ (5 * n + 4)) * p23⁻¹ * (p23 * (1 - X ^ (5 * n + 5)))
      = (1 - X ^ (5 * n + 1)) * (1 - X ^ (5 * n + 4)) * (p23⁻¹ * p23) *
          (1 - X ^ (5 * n + 5)) := by ring
    _ = (1 - X ^ (5 * n + 1)) * (1 - X ^ (5 * n + 4)) * 1 *
          (1 - X ^ (5 * n + 5)) := by rw [inv_mul_eq_one_of_cc1 hp23_cc]
    _ = (1 - X ^ (5 * n + 1)) * (1 - X ^ (5 * n + 4)) * (1 - X ^ (5 * n + 5)) := by ring

private lemma Hpart_split {N M : ℕ} (hNM : N ≤ M) :
    Hpart M = Hpart N * ∏ n ∈ Finset.Ico N M,
      ((1 - (X : PowerSeries ℚ) ^ (5 * n + 1)) * (1 - (X : PowerSeries ℚ) ^ (5 * n + 4)) *
        ((1 - (X : PowerSeries ℚ) ^ (5 * n + 2)) * (1 - (X : PowerSeries ℚ) ^ (5 * n + 3)))⁻¹) := by
  unfold Hpart
  have hdisj : Disjoint (Finset.range N) (Finset.Ico N M) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
    omega
  have hunion : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma agree_H_Hpart {N M : ℕ} (hNM : N + 1 ≤ M) : AgreeUpTo N H (Hpart M) := by
  intro n hn
  have h1 : coeff n H = coeff n (Hpart (n + 1)) := by simp [H]
  rw [h1, Hpart_split (by omega : n + 1 ≤ M)]
  have htail : AgreeUpTo n (∏ k ∈ Finset.Ico (n + 1) M,
      ((1 - (X : PowerSeries ℚ) ^ (5 * k + 1)) * (1 - (X : PowerSeries ℚ) ^ (5 * k + 4)) *
        ((1 - (X : PowerSeries ℚ) ^ (5 * k + 2)) * (1 - (X : PowerSeries ℚ) ^ (5 * k + 3)))⁻¹)) 1 := by
    have hfactor : ∀ k ∈ Finset.Ico (n + 1) M,
        AgreeUpTo n ((1 - (X : PowerSeries ℚ) ^ (5 * k + 1)) *
          (1 - (X : PowerSeries ℚ) ^ (5 * k + 4)) *
          ((1 - (X : PowerSeries ℚ) ^ (5 * k + 2)) *
            (1 - (X : PowerSeries ℚ) ^ (5 * k + 3)))⁻¹) 1 := by
      intro k hk
      have hk1 := (Finset.mem_Ico.mp hk).1
      have h1 := agree_one_sub_X_pow (N := n) (d := 5 * k + 1) (by omega)
      have h4 := agree_one_sub_X_pow (N := n) (d := 5 * k + 4) (by omega)
      have h2 := agree_one_sub_X_pow (N := n) (d := 5 * k + 2) (by omega)
      have h3 := agree_one_sub_X_pow (N := n) (d := 5 * k + 3) (by omega)
      have h23 : AgreeUpTo n ((1 - (X : PowerSeries ℚ) ^ (5 * k + 2)) *
          (1 - (X : PowerSeries ℚ) ^ (5 * k + 3))) 1 := by
        simpa only [one_mul] using agree_mul h2 h3
      have h23_cc : constantCoeff ((1 - (X : PowerSeries ℚ) ^ (5 * k + 2)) *
          (1 - (X : PowerSeries ℚ) ^ (5 * k + 3))) = 1 := by
        rw [map_mul, constantCoeff_one_sub_X_pow (by omega),
          constantCoeff_one_sub_X_pow (by omega), one_mul]
      have hinv := agree_inv h23_cc (map_one constantCoeff) h23
      rw [inv_one] at hinv
      simpa only [one_mul] using agree_mul (agree_mul h1 h4) hinv
    exact agree_prod_one _ _ hfactor
  simpa only [mul_one] using (agree_mul_left (Hpart (n + 1)) htail n le_rfl).symm

private lemma H_mul_Bser : H * Bser = Aser := by
  refine eq_of_forall_agree fun N => ?_
  have h1 := agree_mul (agree_H_Hpart (N := N) (M := N + 1) le_rfl)
    (agree_Bser_Bpart (N := N) (M := N + 1) le_rfl)
  rw [Hpart_mul_Bpart (N + 1)] at h1
  exact agree_trans h1 (agree_symm (agree_Aser_Apart (N := N) (M := N + 1) le_rfl))

private lemma Apart_mul_Bpart (N : ℕ) :
    Apart N * Bpart N = fpart (5 * N) * substPow 5 (by omega) (fpart N) := by
  unfold Apart Bpart fpart
  rw [map_prod]
  have hf5 : (∏ k ∈ Finset.Icc 1 (5 * N), (1 - (X : PowerSeries ℚ) ^ k)) =
      ∏ n ∈ Finset.range N, ((1 - (X : PowerSeries ℚ) ^ (5 * n + 1)) *
        (1 - (X : PowerSeries ℚ) ^ (5 * n + 2)) *
        (1 - (X : PowerSeries ℚ) ^ (5 * n + 3)) *
        (1 - (X : PowerSeries ℚ) ^ (5 * n + 4)) *
        (1 - (X : PowerSeries ℚ) ^ (5 * n + 5))) := by
    clear * -
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, ← ih]
      have hsplit : Finset.Icc 1 (5 * (N + 1)) = Finset.Icc 1 (5 * N) ∪
          {5 * N + 1, 5 * N + 2, 5 * N + 3, 5 * N + 4, 5 * N + 5} := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hsplit, Finset.prod_union]
      · rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_insert (by simp), Finset.prod_insert (by simp),
          Finset.prod_singleton]
        ring
      · rw [Finset.disjoint_left]
        intro x hx hx2
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton] at hx hx2
        omega
  have hs5 : (∏ k ∈ Finset.Icc 1 N, substPow 5 (by omega) (1 - (X : PowerSeries ℚ) ^ k)) =
      ∏ n ∈ Finset.range N, (1 - (X : PowerSeries ℚ) ^ (5 * n + 5)) := by
    have hbij : (∏ k ∈ Finset.Icc 1 N, substPow 5 (by omega) (1 - (X : PowerSeries ℚ) ^ k)) =
        ∏ n ∈ Finset.range N, (1 - (X : PowerSeries ℚ) ^ (5 * (n + 1))) := by
      refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro n hn
        simp only [Finset.mem_range] at hn
        refine ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk1 := (Finset.mem_Icc.mp hk).1
        rw [substPow_one_sub_X_pow (by omega), show k - 1 + 1 = k by omega]
    rw [hbij]
    refine Finset.prod_congr rfl fun n _ => ?_
    ring_nf
  rw [hf5, hs5, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun n _ => ?_
  ring

private lemma agree_substPow {k N : ℕ} (hk : 0 < k) {F G : PowerSeries ℚ}
    (h : AgreeUpTo N F G) : AgreeUpTo (k * N) (substPow k hk F) (substPow k hk G) := by
  intro m hm
  rw [coeff_substPow hk, coeff_substPow hk]
  split_ifs with hd
  · exact h (m / k) (Nat.div_le_of_le_mul hm)
  · rfl

private lemma Aser_mul_Bser : Aser * Bser = f * substPow 5 (by omega) f := by
  refine eq_of_forall_agree fun N => ?_
  have hL := agree_mul (agree_Aser_Apart (N := N) (M := N + 1) le_rfl)
    (agree_Bser_Bpart (N := N) (M := N + 1) le_rfl)
  rw [Apart_mul_Bpart (N + 1)] at hL
  have hf1 : AgreeUpTo N f (fpart (5 * (N + 1))) := agree_f_fpart (by omega)
  have hf2 : AgreeUpTo N (substPow 5 (by omega) f)
      (substPow 5 (by omega) (fpart (N + 1))) :=
    agree_mono (by omega : N ≤ 5 * N) (agree_substPow (by omega) (agree_f_fpart (by omega)))
  exact agree_trans hL (agree_symm (agree_mul hf1 hf2))

-- Part 3: Finite polynomial Jacobi Triple Product (signed specialization)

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
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    have hcard : M - 1 + 1 - 1 = M - 1 := by omega
    rw [hcard, ← map_pow, ← pow_mul]
  rw [hshift]
  have hfirst : Polynomial.C (qVar ^ 2) * ZVar + Polynomial.C (qVar ^ (2 * 1 - 1)) =
      Polynomial.C qVar * (1 + Polynomial.C qVar * ZVar) := by
    have hexp : (2 * 1 - 1 : ℕ) = 1 := rfl
    rw [hexp, pow_one, sq, map_mul]
    ring
  rw [hfirst]
  have hexp1 : qVar ^ (2 * (M - 1)) * qVar = qVar ^ (2 * M - 1) := by
    rw [← pow_succ]; congr 1; omega
  have hPA : PmatA M = (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
      ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1))) := by
    unfold PmatA
    rw [hsplitM, Finset.prod_insert (by simp; omega)]
  rw [hPA]
  calc (ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
        (Polynomial.C qVar * (1 + Polynomial.C qVar * ZVar) *
          (Polynomial.C (qVar ^ (2 * (M - 1))) *
            ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))))
      = (Polynomial.C (qVar ^ (2 * (M - 1))) * Polynomial.C qVar) *
          (1 + Polynomial.C qVar * ZVar) *
          ((ZVar + Polynomial.C (qVar ^ (2 * M - 1))) *
            ∏ m ∈ Finset.Icc 1 (M - 1), (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) := by ring
    _ = _ := by rw [← map_mul, hexp1]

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
    set g : Polynomial QPoly := (ZVar + Polynomial.C (qVar ^ (2 * M + 1))) *
      (1 + Polynomial.C (qVar ^ (2 * M + 1)) * ZVar)
    have hg_eq : g = Polynomial.C (qVar ^ (2 * M + 1)) * ZVar ^ 2 +
        Polynomial.C (1 + qVar ^ (2 * M + 1) * qVar ^ (2 * M + 1)) * ZVar +
        Polynomial.C (qVar ^ (2 * M + 1)) := by
      dsimp only [g]
      simp only [map_add, map_one, map_mul]
      ring
    have hg_deg : g.natDegree ≤ 2 := by
      rw [hg_eq]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [ZVar])
      · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp [ZVar])
    have hg_top : g.coeff 2 = qVar ^ (2 * M + 1) := by
      rw [hg_eq, Polynomial.coeff_add, Polynomial.coeff_add,
        show ZVar = Polynomial.X from rfl, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      simp
    rw [hstep]
    refine ⟨le_trans Polynomial.natDegree_mul_le (by omega), ?_⟩
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Pmat M).coeff i * g.coeff j)]
    have hterm : ∀ i ∈ Finset.range (2 * (M + 1) + 1),
        (Pmat M).coeff i * g.coeff (2 * (M + 1) - i) =
          if i = 2 * M then (Pmat M).coeff (2 * M) * g.coeff 2 else 0 := by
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
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg hgt2), mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ (2 * M)]
    have hmem : 2 * M ∈ Finset.range (2 * (M + 1) + 1) := Finset.mem_range.mpr (by omega)
    rw [if_pos hmem, ih.2, hg_top, ← pow_add]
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

-- Signed specialization to PowerSeries ℚ

private def sgn (k : ℤ) : ℚ := if k % 2 = 0 then 1 else -1

private lemma sgn_zero : sgn 0 = 1 := by simp [sgn]

private lemma sgn_neg (k : ℤ) : sgn (-k) = sgn k := by
  simp only [sgn]
  have h : (-k) % 2 = 0 ↔ k % 2 = 0 := by omega
  simp [h]

private lemma sgn_add (k l : ℤ) : sgn (k + l) = sgn k * sgn l := by
  simp only [sgn]
  have h : (k + l) % 2 = 0 ↔ (k % 2 = 0 ↔ l % 2 = 0) := by omega
  split_ifs <;> simp_all <;> norm_num

private lemma sgn_sub (k l : ℤ) : sgn (k - l) = sgn k * sgn l := by
  rw [sub_eq_add_neg, sgn_add, sgn_neg]

private lemma sgn_natCast (n : ℕ) : sgn (n : ℤ) = (-1 : ℚ) ^ n := by
  induction n with
  | zero => simp [sgn]
  | succ n ih =>
    push_cast
    rw [sgn_add, ih, show sgn 1 = -1 from by simp [sgn], pow_succ]

private lemma sgn_sq (k : ℤ) : sgn k * sgn k = 1 := by
  simp only [sgn]
  split_ifs <;> norm_num

private noncomputable def evalPow (a : ℕ) : QPoly →+* PowerSeries ℚ :=
  Polynomial.eval₂RingHom (Int.castRingHom (PowerSeries ℚ)) ((PowerSeries.X : PowerSeries ℚ) ^ a)

private lemma evalPow_qVar (a : ℕ) : evalPow a qVar = (PowerSeries.X : PowerSeries ℚ) ^ a := by
  simp [evalPow, qVar]

private lemma evalPow_one_sub (a d : ℕ) :
    evalPow a (1 - qVar ^ d) = 1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * d) := by
  rw [map_sub, map_one, map_pow, evalPow_qVar, ← pow_mul]

private noncomputable def jtpProdNeg (a b M : ℕ) : PowerSeries ℚ :=
  ∏ m ∈ Finset.Icc 1 M,
    ((1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m)) *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a - b)) *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a + b)))

private lemma jtp_coeff_neg {a b N M d : ℕ} (hba : b < a)
    (hM : 2 * N + 2 ≤ M) (hd : d ≤ N) :
    PowerSeries.coeff d (jtpProdNeg a b M) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        if (a : ℤ) * k ^ 2 + (b : ℤ) * k = (d : ℤ) then sgn k else 0 := by
  let φ : Polynomial QPoly →+* PowerSeries ℚ :=
    Polynomial.eval₂RingHom (evalPow a) (-(PowerSeries.X : PowerSeries ℚ) ^ b)
  have hX : φ ZVar = -(PowerSeries.X : PowerSeries ℚ) ^ b := Polynomial.eval₂_X _ _
  have hLHS : φ (Polynomial.C (Qprod M) * Pmat M) =
      (-1 : ℚ) ^ M • ((PowerSeries.X : PowerSeries ℚ) ^ (M * b) * jtpProdNeg a b M) := by
    rw [map_mul, show φ (Polynomial.C (Qprod M)) = evalPow a (Qprod M) from Polynomial.eval₂_C _ _]
    unfold Qprod Pmat PmatA PmatB jtpProdNeg
    rw [map_prod, map_mul, map_prod, map_prod]
    have hA : (∏ m ∈ Finset.Icc 1 M, φ (ZVar + Polynomial.C (qVar ^ (2 * m - 1)))) =
        (-1 : ℚ) ^ M • ((PowerSeries.X : PowerSeries ℚ) ^ (M * b) *
          ∏ m ∈ Finset.Icc 1 M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a - b))) := by
      have hterm : ∀ m ∈ Finset.Icc 1 M,
          φ (ZVar + Polynomial.C (qVar ^ (2 * m - 1))) =
            (-(PowerSeries.X : PowerSeries ℚ) ^ b) *
              (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a - b)) := by
        intro m hm
        have hm1 := (Finset.mem_Icc.mp hm).1
        rw [map_add, hX,
          show φ (Polynomial.C (qVar ^ (2 * m - 1))) = evalPow a (qVar ^ (2 * m - 1)) from
            Polynomial.eval₂_C _ _,
          map_pow, evalPow_qVar, ← pow_mul, mul_sub, mul_one, neg_mul, ← pow_add]
        have hexp : b + (2 * a * m - a - b) = a * (2 * m - 1) := by
          have : 2 * a * m ≥ a + b := by nlinarith
          have : a * (2 * m - 1) = 2 * a * m - a := by
            rw [Nat.mul_sub_left_distrib, mul_one]; ring_nf
          omega
        rw [hexp]
        ring
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
      have hcard : M + 1 - 1 = M := by omega
      rw [hcard, neg_pow, ← pow_mul, mul_comm b M, Algebra.smul_def, map_pow, map_neg, map_one]
      ring
    have hB : (∏ m ∈ Finset.Icc 1 M, φ (1 + Polynomial.C (qVar ^ (2 * m - 1)) * ZVar)) =
        ∏ m ∈ Finset.Icc 1 M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m - a + b)) := by
      refine Finset.prod_congr rfl fun m hm => ?_
      have hm1 := (Finset.mem_Icc.mp hm).1
      rw [map_add, map_one, map_mul, hX,
        show φ (Polynomial.C (qVar ^ (2 * m - 1))) = evalPow a (qVar ^ (2 * m - 1)) from
          Polynomial.eval₂_C _ _,
        map_pow, evalPow_qVar, ← pow_mul, mul_neg, ← pow_add, ← sub_eq_add_neg]
      have hexp : a * (2 * m - 1) = 2 * a * m - a := by
        rw [Nat.mul_sub_left_distrib, mul_one]; ring_nf
      rw [hexp]
    have hQ : (∏ i ∈ Finset.Icc 1 M, evalPow a (1 - qVar ^ (2 * i))) =
        ∏ m ∈ Finset.Icc 1 M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (2 * a * m)) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [evalPow_one_sub]
      congr 2; ring
    rw [hA, hB, hQ]
    simp only [Finset.prod_mul_distrib, Algebra.smul_def]
    ring
  have hRHS : φ (Polynomial.C (Qprod M) * Pmat M) =
      ∑ j ∈ Finset.range (2 * M + 1),
        (-1 : ℚ) ^ j • (evalPow a (Qprod M * (Pmat M).coeff j) *
          (PowerSeries.X : PowerSeries ℚ) ^ (j * b)) := by
    have hdeg : (Polynomial.C (Qprod M) * Pmat M).natDegree ≤ 2 * M :=
      le_trans (Polynomial.natDegree_C_mul_le _ _) (Pmat_deg_and_top M).1
    have hsum := Polynomial.as_sum_range' (Polynomial.C (Qprod M) * Pmat M) (2 * M + 1) (by omega)
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      show φ (Polynomial.C ((Polynomial.C (Qprod M) * Pmat M).coeff j)) =
        evalPow a ((Polynomial.C (Qprod M) * Pmat M).coeff j) from Polynomial.eval₂_C _ _,
      show φ Polynomial.X = -(PowerSeries.X : PowerSeries ℚ) ^ b from hX,
      Polynomial.coeff_C_mul, neg_pow, ← pow_mul, mul_comm b j, Algebra.smul_def,
      map_pow, map_neg, map_one]
    ring
  have hcoeff := congrArg (fun p => (-1 : ℚ) ^ M * PowerSeries.coeff (M * b + d) p)
    (hLHS.symm.trans hRHS)
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_X_pow_mul'] at hcoeff
  have hle0 : M * b ≤ M * b + d := by omega
  rw [if_pos hle0, Nat.add_sub_cancel_left] at hcoeff
  have hsignM : (-1 : ℚ) ^ M * (-1 : ℚ) ^ M = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [← mul_assoc, hsignM, one_mul] at hcoeff
  rw [hcoeff, map_sum, Finset.mul_sum]
  have hterm_val : ∀ j ∈ Finset.range (2 * M + 1),
      (-1 : ℚ) ^ M * PowerSeries.coeff (M * b + d)
        ((-1 : ℚ) ^ j • (evalPow a (Qprod M * (Pmat M).coeff j) *
          (PowerSeries.X : PowerSeries ℚ) ^ (j * b))) =
      if (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) = (d : ℤ)
      then sgn ((j : ℤ) - (M : ℤ)) else 0 := by
    intro j hj
    have hjle : j ≤ 2 * M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    set r := ((j : ℤ) - (M : ℤ)).natAbs
    have hrM : r ≤ M := by dsimp only [r]; omega
    rw [map_smul, smul_eq_mul, Qprod_mul_Pmat_coeff M j hjle]
    simp only [map_mul, map_pow, evalPow_qVar, ← pow_mul, map_prod, evalPow_one_sub]
    set P1 : PowerSeries ℚ :=
      ∏ i ∈ Finset.Icc (M - r + 1) M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (2 * i)))
    set P2 : PowerSeries ℚ :=
      ∏ i ∈ Finset.Icc (M + r + 1) (2 * M), (1 - (PowerSeries.X : PowerSeries ℚ) ^ (a * (2 * i)))
    have hrew : (PowerSeries.X : PowerSeries ℚ) ^ (a * r ^ 2) * P1 * P2 *
        (PowerSeries.X : PowerSeries ℚ) ^ (j * b) =
        (PowerSeries.X : PowerSeries ℚ) ^ (a * r ^ 2 + j * b) * (P1 * P2) := by
      rw [pow_add]; ring
    rw [hrew, PowerSeries.coeff_X_pow_mul']
    have hquad_eq : ((a * r ^ 2 + j * b : ℕ) : ℤ) =
        (M * b : ℕ) + ((a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ))) := by
      have hsq : (r : ℤ) ^ 2 = ((j : ℤ) - (M : ℤ)) ^ 2 := Int.natAbs_sq _
      push_cast
      rw [hsq]
      ring
    have hquad_ge : (r : ℤ) ≤ (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) := by
      have hsq : (r : ℤ) ^ 2 = ((j : ℤ) - (M : ℤ)) ^ 2 := Int.natAbs_sq _
      have habs : -((r : ℤ)) ≤ (j : ℤ) - (M : ℤ) := neg_le_of_abs_le (by simp [r])
      rw [← hsq]
      have h1 : (b : ℤ) * (-(r : ℤ)) ≤ (b : ℤ) * ((j : ℤ) - (M : ℤ)) :=
        mul_le_mul_of_nonneg_left habs (by omega)
      have hab : (b : ℤ) + 1 ≤ (a : ℤ) := by omega
      have hb0 : (0 : ℤ) ≤ (b : ℤ) := by omega
      rcases eq_or_ne r 0 with hr0 | hr0
      · rw [hr0] at h1 ⊢
        simp at h1 ⊢
        linarith
      · have hr1 : (1 : ℤ) ≤ (r : ℤ) := by omega
        have h2 : ((b : ℤ) + 1) * (r : ℤ) ^ 2 ≤ (a : ℤ) * (r : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_right hab (sq_nonneg _)
        have h3 : (r : ℤ) ≤ (r : ℤ) ^ 2 := by nlinarith
        have h4 : (b : ℤ) * (r : ℤ) ≤ (b : ℤ) * (r : ℤ) ^ 2 :=
          mul_le_mul_of_nonneg_left h3 hb0
        linarith
    have hsgn_eq : (-1 : ℚ) ^ M * (-1 : ℚ) ^ j = sgn ((j : ℤ) - (M : ℤ)) := by
      rw [sgn_sub, sgn_natCast, sgn_natCast, mul_comm]
    by_cases hrN : r ≤ N
    · have hP1 : AgreeUpTo d P1 1 := agree_prod_one_sub_high _ _ fun i hi => by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hiN : N + 3 ≤ i := by omega
        have ha1 : 1 ≤ a := by omega
        nlinarith
      have hP2 : AgreeUpTo d P2 1 := agree_prod_one_sub_high _ _ fun i hi => by
        have hi1 := (Finset.mem_Icc.mp hi).1
        have hiN : N + 3 ≤ i := by omega
        have ha1 : 1 ≤ a := by omega
        nlinarith
      have hP12 : AgreeUpTo d (P1 * P2) 1 := by
        have h := agree_mul_right P2 hP1
        rw [one_mul] at h
        exact agree_trans h hP2
      split_ifs with hle hEq
      · have hsub_le : M * b + d - (a * r ^ 2 + j * b) ≤ d := by omega
        rw [hP12 _ hsub_le, PowerSeries.coeff_one]
        have hz : M * b + d - (a * r ^ 2 + j * b) = 0 := by omega
        simp [hz, hsgn_eq]
      · have hsub_le : M * b + d - (a * r ^ 2 + j * b) ≤ d := by omega
        rw [hP12 _ hsub_le, PowerSeries.coeff_one]
        have hnz : M * b + d - (a * r ^ 2 + j * b) ≠ 0 := by omega
        simp [hnz]
      · exfalso; omega
      · simp
    · have hgt : M * b + d < a * r ^ 2 + j * b := by omega
      have hnotle : ¬ (a * r ^ 2 + j * b ≤ M * b + d) := by omega
      have hneq : (a : ℤ) * ((j : ℤ) - (M : ℤ)) ^ 2 + (b : ℤ) * ((j : ℤ) - (M : ℤ)) ≠ (d : ℤ) := by
        omega
      rw [if_neg hnotle, if_neg hneq]
      simp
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

-- Part 4: Three JTP consequences: phi * f2 = f^2, Aser = theta(5,3), Bser = theta(5,1)

private lemma coeff_phi_eq_sum (m : ℕ) :
    coeff m phi = ∑ k ∈ Finset.Icc (-(m : ℤ)) m, if k ^ 2 = (m : ℤ) then sgn k else 0 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, sq_eq_zero_iff,
      ↓reduceIte, sgn_zero]
    simp [phi]
  · set s := Nat.sqrt m
    have hphi : coeff m phi = if s * s = m then 2 * (-1 : ℚ) ^ s else 0 := by
      simp [phi, hm0, s]
    rw [hphi]
    by_cases hsq : s * s = m
    · rw [if_pos hsq]
      have hs_pos : 0 < s := by
        by_contra h0
        have : s = 0 := by omega
        rw [this, mul_zero] at hsq
        exact hm0 hsq.symm
      have hs_le : s ≤ m := by
        calc s ≤ s * s := Nat.le_mul_self s
          _ = m := hsq
      have hmem1 : (s : ℤ) ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.mpr (by omega)
      have hmem2 : -(s : ℤ) ∈ Finset.Icc (-(m : ℤ)) m := Finset.mem_Icc.mpr (by omega)
      have hne : (s : ℤ) ≠ -(s : ℤ) := by omega
      have hterm : ∀ k ∈ Finset.Icc (-(m : ℤ)) m,
          (if k ^ 2 = (m : ℤ) then sgn k else 0) =
            if k = (s : ℤ) ∨ k = -(s : ℤ) then sgn k else 0 := by
        intro k _
        have hiff : k ^ 2 = (m : ℤ) ↔ k = (s : ℤ) ∨ k = -(s : ℤ) := by
          have hm_eq : (m : ℤ) = (s : ℤ) ^ 2 := by zify [← hsq]; ring
          rw [hm_eq, sq_eq_sq_iff_eq_or_eq_neg]
        simp [hiff]
      rw [Finset.sum_congr rfl hterm]
      have hsum_pair : (∑ k ∈ Finset.Icc (-(m : ℤ)) m,
          if k = (s : ℤ) ∨ k = -(s : ℤ) then sgn k else 0) =
          sgn (s : ℤ) + sgn (-(s : ℤ)) := by
        rw [Finset.sum_eq_add (s : ℤ) (-(s : ℤ)) hne
          (fun k _ hk => by simp [hk.1, hk.2])
          (fun h => absurd hmem1 h)
          (fun h => absurd hmem2 h)]
        simp
      rw [hsum_pair, sgn_neg, sgn_natCast]
      ring
    · rw [if_neg hsq]
      symm
      refine Finset.sum_eq_zero fun k _ => ?_
      have hk_ne : k ^ 2 ≠ (m : ℤ) := by
        intro hk
        have hnat : k.natAbs * k.natAbs = m := by
          have hsq' : (k.natAbs : ℤ) ^ 2 = (m : ℤ) := by rw [Int.natAbs_sq]; exact hk
          exact Int.ofNat.inj (by
            rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Nat.cast_mul, ← sq]
            exact hsq')
        have hsqrt : Nat.sqrt m = k.natAbs := by
          rw [← hnat, Nat.sqrt_eq]
        exact hsq (by dsimp only [s]; rw [hsqrt, hnat])
      simp [hk_ne]

private lemma phi_mul_f2_eq_f_sq : phi * substPow 2 (by omega) f = f ^ 2 := by
  refine eq_of_forall_agree fun N => ?_
  set M := 2 * N + 2
  have h1 : AgreeUpTo N phi (jtpProdNeg 1 0 M) := by
    intro d hd
    rw [jtp_coeff_neg (a := 1) (b := 0) (N := N) (M := M) (by omega) le_rfl hd]
    rw [coeff_phi_eq_sum d]
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
    have hdM : d ≤ M := by omega
    refine Finset.sum_subset
      (Finset.Icc_subset_Icc (show -(M : ℤ) ≤ -(d : ℤ) by omega) (show (d : ℤ) ≤ M by omega))
      fun k _ hk => ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hk
    have hgt : (d : ℤ) < 1 * k ^ 2 + 0 * k := by
      have habs : (d : ℤ) + 1 ≤ k.natAbs := by
        by_cases hk0 : k < -(d : ℤ)
        · omega
        · have := hk (by omega); omega
      have hsq : (k : ℤ) ^ 2 = (k.natAbs : ℤ) ^ 2 := (Int.natAbs_sq k).symm
      nlinarith
    simp only [one_mul, zero_mul, add_zero] at hgt
    simp [ne_of_gt hgt]
  have hf2 : AgreeUpTo N (substPow 2 (by omega) f) (substPow 2 (by omega) (fpart M)) :=
    agree_mono (by omega : N ≤ 2 * N) (agree_substPow (by omega) (agree_f_fpart (by omega)))
  have hL : AgreeUpTo N (phi * substPow 2 (by omega) f)
      (jtpProdNeg 1 0 M * substPow 2 (by omega) (fpart M)) :=
    agree_mul h1 hf2
  have hprod : jtpProdNeg 1 0 M * substPow 2 (by omega) (fpart M) = (fpart (2 * M)) ^ 2 := by
    unfold jtpProdNeg fpart
    rw [map_prod]
    have hsplit : (∏ m ∈ Finset.Icc 1 M,
        ((1 - (X : PowerSeries ℚ) ^ (2 * 1 * m)) *
          (1 - (X : PowerSeries ℚ) ^ (2 * 1 * m - 1 - 0)) *
          (1 - (X : PowerSeries ℚ) ^ (2 * 1 * m - 1 + 0)))) *
        (∏ k ∈ Finset.Icc 1 M, substPow 2 (by omega) (1 - (X : PowerSeries ℚ) ^ k)) =
        ∏ m ∈ Finset.Icc 1 M,
          ((1 - (X : PowerSeries ℚ) ^ (2 * m)) * (1 - (X : PowerSeries ℚ) ^ (2 * m - 1))) ^ 2 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m _ => ?_
      rw [substPow_one_sub_X_pow (by omega)]
      have hexp1 : 2 * 1 * m = 2 * m := by ring
      have hexp2 : 2 * 1 * m - 1 - 0 = 2 * m - 1 := by omega
      have hexp3 : 2 * 1 * m - 1 + 0 = 2 * m - 1 := by omega
      rw [hexp1, hexp2, hexp3]
      ring
    rw [hsplit, Finset.prod_pow]
    congr 1
    clear * -
    induction M with
    | zero => simp
    | succ M ih =>
      have h1 : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (2 * (M + 1)) =
          insert (2 * M + 2) (insert (2 * M + 1) (Finset.Icc 1 (2 * M))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.prod_insert (by simp), ih, h2,
        Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
      have ha : 2 * (M + 1) = 2 * M + 2 := by ring
      have hb : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
      rw [hb]
      ring
  have hR : AgreeUpTo N ((fpart (2 * M)) ^ 2) (f ^ 2) := by
    have hf1 := agree_symm (agree_f_fpart (N := N) (M := 2 * M) (by omega))
    rw [sq, sq]
    exact agree_mul hf1 hf1
  rw [hprod] at hL
  exact agree_trans hL hR

private noncomputable def thetaHalf (c : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, if k * (5 * k + c) = 2 * (n : ℤ) then sgn k else 0

private lemma coeff_thetaHalf_eq {c : ℤ} (hc : c = 1 ∨ c = 3) (n M : ℕ) (hM : n ≤ M) :
    coeff n (thetaHalf c) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, if k * (5 * k + c) = 2 * (n : ℤ) then sgn k else 0 := by
  simp only [thetaHalf, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  have hgt : 2 * (n : ℤ) < k * (5 * k + c) := by
    have habs : (n : ℤ) + 1 ≤ k.natAbs := by
      by_cases hk0 : k < -(n : ℤ)
      · omega
      · have := hk (by omega); omega
    have hsq : (k : ℤ) ^ 2 = (k.natAbs : ℤ) ^ 2 := (Int.natAbs_sq k).symm
    have hc_le : -(3 : ℤ) * (k.natAbs : ℤ) ≤ c * k := by
      rcases hc with rfl | rfl <;>
        have := neg_abs_le k <;>
        have := le_abs_self k <;>
        nlinarith [Int.natCast_natAbs k]
    have hcalc : k * (5 * k + c) = 5 * (k.natAbs : ℤ) ^ 2 + c * k := by
      rw [← hsq]; ring
    nlinarith
  simp [ne_of_gt hgt]

private lemma Aser_eq_thetaHalf : Aser = thetaHalf 3 := by
  refine substPow_injective (k := 2) (by omega) ?_
  refine eq_of_forall_agree fun N => ?_
  set M := 2 * N + 2
  have h1 : AgreeUpTo N (substPow 2 (by omega) Aser) (substPow 2 (by omega) (Apart M)) :=
    agree_mono (by omega : N ≤ 2 * N) (agree_substPow (by omega) (agree_Aser_Apart (by omega)))
  have hprod : substPow 2 (by omega) (Apart M) = jtpProdNeg 5 3 M := by
    unfold Apart jtpProdNeg
    rw [map_prod]
    refine Finset.prod_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    · intro n1 _ n2 _ heq; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n _
      rw [map_mul, map_mul, substPow_one_sub_X_pow (by omega), substPow_one_sub_X_pow (by omega),
        substPow_one_sub_X_pow (by omega)]
      have e1 : 2 * (5 * n + 1) = 2 * 5 * (n + 1) - 5 - 3 := by omega
      have e2 : 2 * (5 * n + 4) = 2 * 5 * (n + 1) - 5 + 3 := by omega
      have e3 : 2 * (5 * n + 5) = 2 * 5 * (n + 1) := by ring
      rw [e1, e2, e3]
      ring
  rw [hprod] at h1
  refine agree_trans h1 ?_
  intro d hd
  rw [jtp_coeff_neg (a := 5) (b := 3) (N := N) (M := M) (by omega) le_rfl hd]
  rw [coeff_substPow (by omega)]
  by_cases hd2 : 2 ∣ d
  · rcases hd2 with ⟨q, rfl⟩
    rw [if_pos (dvd_mul_right 2 q), Nat.mul_div_cancel_left q (by omega)]
    rw [coeff_thetaHalf_eq (Or.inr rfl) q M (by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : ((5 : ℕ) : ℤ) * k ^ 2 + ((3 : ℕ) : ℤ) * k = ((2 * q : ℕ) : ℤ) ↔
        k * (5 * k + 3) = 2 * (q : ℤ) := by
      push_cast; constructor <;> intro h <;> linarith
    simp only [heq]
  · rw [if_neg hd2]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : ((5 : ℕ) : ℤ) * k ^ 2 + ((3 : ℕ) : ℤ) * k ≠ (d : ℤ) := by
      intro h
      push_cast at h
      have heven : (5 * k ^ 2 + 3 * k) % 2 = 0 := by
        rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have : 5 * (t + t) ^ 2 + 3 * (t + t) = 2 * (10 * t ^ 2 + 3 * t) := by ring
          rw [this]; omega
        · have : 5 * (2 * t + 1) ^ 2 + 3 * (2 * t + 1) = 2 * (10 * t ^ 2 + 13 * t + 4) := by ring
          rw [this]; omega
      omega
    push_cast at hne ⊢
    simp [hne]

private lemma Bser_eq_thetaHalf : Bser = thetaHalf 1 := by
  refine substPow_injective (k := 2) (by omega) ?_
  refine eq_of_forall_agree fun N => ?_
  set M := 2 * N + 2
  have h1 : AgreeUpTo N (substPow 2 (by omega) Bser) (substPow 2 (by omega) (Bpart M)) :=
    agree_mono (by omega : N ≤ 2 * N) (agree_substPow (by omega) (agree_Bser_Bpart (by omega)))
  have hprod : substPow 2 (by omega) (Bpart M) = jtpProdNeg 5 1 M := by
    unfold Bpart jtpProdNeg
    rw [map_prod]
    refine Finset.prod_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    · intro n1 _ n2 _ heq; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro n _
      rw [map_mul, map_mul, substPow_one_sub_X_pow (by omega), substPow_one_sub_X_pow (by omega),
        substPow_one_sub_X_pow (by omega)]
      have e1 : 2 * (5 * n + 2) = 2 * 5 * (n + 1) - 5 - 1 := by omega
      have e2 : 2 * (5 * n + 3) = 2 * 5 * (n + 1) - 5 + 1 := by omega
      have e3 : 2 * (5 * n + 5) = 2 * 5 * (n + 1) := by ring
      rw [e1, e2, e3]
      ring
  rw [hprod] at h1
  refine agree_trans h1 ?_
  intro d hd
  rw [jtp_coeff_neg (a := 5) (b := 1) (N := N) (M := M) (by omega) le_rfl hd]
  rw [coeff_substPow (by omega)]
  by_cases hd2 : 2 ∣ d
  · rcases hd2 with ⟨q, rfl⟩
    rw [if_pos (dvd_mul_right 2 q), Nat.mul_div_cancel_left q (by omega)]
    rw [coeff_thetaHalf_eq (Or.inl rfl) q M (by omega)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq : ((5 : ℕ) : ℤ) * k ^ 2 + ((1 : ℕ) : ℤ) * k = ((2 * q : ℕ) : ℤ) ↔
        k * (5 * k + 1) = 2 * (q : ℤ) := by
      push_cast; constructor <;> intro h <;> linarith
    simp only [heq]
  · rw [if_neg hd2]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : ((5 : ℕ) : ℤ) * k ^ 2 + ((1 : ℕ) : ℤ) * k ≠ (d : ℤ) := by
      intro h
      push_cast at h
      have heven : (5 * k ^ 2 + 1 * k) % 2 = 0 := by
        rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have : 5 * (t + t) ^ 2 + 1 * (t + t) = 2 * (10 * t ^ 2 + t) := by ring
          rw [this]; omega
        · have : 5 * (2 * t + 1) ^ 2 + 1 * (2 * t + 1) = 2 * (10 * t ^ 2 + 11 * t + 3) := by ring
          rw [this]; omega
      omega
    push_cast at hne ⊢
    simp only [one_mul] at hne
    simp [hne]

-- Part 5: 5-dissection of phi and 2D lattice bijections

private noncomputable def theta5 (c : ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, if 5 * k ^ 2 + c * k = (n : ℤ) then sgn k else 0

private noncomputable def Xtheta : PowerSeries ℚ := theta5 2
private noncomputable def Ytheta : PowerSeries ℚ := theta5 4

private lemma coeff_theta5_eq {c : ℤ} (hc : c = 2 ∨ c = 4) (n M : ℕ) (hM : n ≤ M) :
    coeff n (theta5 c) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, if 5 * k ^ 2 + c * k = (n : ℤ) then sgn k else 0 := by
  simp only [theta5, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  have hgt : (n : ℤ) < 5 * k ^ 2 + c * k := by
    have habs : (n : ℤ) + 1 ≤ k.natAbs := by
      by_cases hk0 : k < -(n : ℤ)
      · omega
      · have := hk (by omega); omega
    have hsq : (k : ℤ) ^ 2 = (k.natAbs : ℤ) ^ 2 := (Int.natAbs_sq k).symm
    have hc_le : -(4 : ℤ) * (k.natAbs : ℤ) ≤ c * k := by
      rcases hc with rfl | rfl <;>
        have := neg_abs_le k <;>
        have := le_abs_self k <;>
        nlinarith [Int.natCast_natAbs k]
    have hcalc : 5 * k ^ 2 + c * k = 5 * (k.natAbs : ℤ) ^ 2 + c * k := by
      rw [← hsq]
    nlinarith
  simp [ne_of_gt hgt]

private lemma coeff_phi_eq_large (n M : ℕ) (hM : n ≤ M) :
    coeff n phi = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, if k ^ 2 = (n : ℤ) then sgn k else 0 := by
  rw [coeff_phi_eq_sum n]
  refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun k _ hk => ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  have hgt : (n : ℤ) < k ^ 2 := by
    have habs : (n : ℤ) + 1 ≤ k.natAbs := by
      by_cases hk0 : k < -(n : ℤ)
      · omega
      · have := hk (by omega); omega
    have hsq : (k : ℤ) ^ 2 = (k.natAbs : ℤ) ^ 2 := (Int.natAbs_sq k).symm
    nlinarith
  simp [ne_of_gt hgt]

private lemma sgn_eq_of_par {a b : ℤ} (h : a % 2 = 0 ↔ b % 2 = 0) : sgn a = sgn b := by
  simp only [sgn]
  by_cases ha : a % 2 = 0
  · simp [ha, h.mp ha]
  · simp [ha, mt h.mpr ha]

private lemma int_sq_mod_five (k : ℤ) :
    (k % 5 = 0 ∧ k ^ 2 % 5 = 0) ∨
    ((k % 5 = 1 ∨ k % 5 = 4) ∧ k ^ 2 % 5 = 1) ∨
    ((k % 5 = 2 ∨ k % 5 = 3) ∧ k ^ 2 % 5 = 4) := by
  have hk : k = 5 * (k / 5) + k % 5 := by omega
  have hr : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
  rcases hr with h | h | h | h | h
  · left; refine ⟨h, ?_⟩; rw [hk, h]; ring_nf; omega
  · right; left; refine ⟨Or.inl h, ?_⟩; rw [hk, h]; ring_nf; omega
  · right; right; refine ⟨Or.inl h, ?_⟩; rw [hk, h]; ring_nf; omega
  · right; right; refine ⟨Or.inr h, ?_⟩; rw [hk, h]; ring_nf; omega
  · right; left; refine ⟨Or.inr h, ?_⟩; rw [hk, h]; ring_nf; omega

private lemma phi_five_dissection :
    phi = substPow 5 (by omega) phi5 - 2 • ((X : PowerSeries ℚ) * substPow 5 (by omega) Xtheta) +
      2 • ((X : PowerSeries ℚ) ^ 4 * substPow 5 (by omega) Ytheta) := by
  ext n
  have hX1 : coeff n ((X : PowerSeries ℚ) * substPow 5 (by omega) Xtheta) =
      if 1 ≤ n ∧ 5 ∣ (n - 1) then coeff ((n - 1) / 5) Xtheta else 0 := by
    rw [show (X : PowerSeries ℚ) = (X : PowerSeries ℚ) ^ 1 from (pow_one _).symm,
      PowerSeries.coeff_X_pow_mul']
    by_cases h1 : 1 ≤ n
    · rw [if_pos h1, coeff_substPow (by omega)]
      by_cases h5 : 5 ∣ (n - 1) <;> simp [h1, h5]
    · simp [h1]
  have hX4 : coeff n ((X : PowerSeries ℚ) ^ 4 * substPow 5 (by omega) Ytheta) =
      if 4 ≤ n ∧ 5 ∣ (n - 4) then coeff ((n - 4) / 5) Ytheta else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases h4 : 4 ≤ n
    · rw [if_pos h4, coeff_substPow (by omega)]
      by_cases h5 : 5 ∣ (n - 4) <;> simp [h4, h5]
    · simp [h4]
  rw [map_add, map_sub, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    hX1, hX4, phi5_eq_substPow, substPow_comp (by omega) (by omega),
    coeff_substPow (by omega), coeff_phi_eq_sum n]
  have hmod : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rcases hmod with hr | hr | hr | hr | hr
  · have hn1 : ¬ (1 ≤ n ∧ 5 ∣ (n - 1)) := by omega
    have hn4 : ¬ (4 ≤ n ∧ 5 ∣ (n - 4)) := by omega
    rw [if_neg hn1, if_neg hn4, mul_zero, sub_zero, add_zero]
    by_cases h25 : 5 * 5 ∣ n
    · rw [if_pos h25]
      rcases h25 with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q (by omega), coeff_phi_eq_sum q]
      symm
      refine Finset.sum_of_injOn (fun m => 5 * m) ?_ ?_ ?_ ?_
      · intro m1 _ m2 _ heq; dsimp only at heq; omega
      · intro m hm; simp only [Finset.mem_coe, Finset.mem_Icc] at hm ⊢; omega
      · intro k hk hnot
        simp only [Finset.mem_coe, Finset.mem_Icc, Set.mem_image, not_exists, not_and] at hk hnot
        have hne : k ^ 2 ≠ ((5 * 5 * q : ℕ) : ℤ) := by
          intro hsq
          have hm5 : k ^ 2 % 5 = 0 := by omega
          rcases int_sq_mod_five k with ⟨hk0, _⟩ | ⟨_, h1⟩ | ⟨_, h4⟩
          · have hkq : (k / 5).natAbs ≤ q := by
              have hk5 : k = 5 * (k / 5) := by omega
              have hq1 : (k / 5) ^ 2 = (q : ℤ) := by
                rw [hk5, mul_pow] at hsq; push_cast at hsq; linarith
              by_contra hlt
              have hlt' : (q : ℤ) + 1 ≤ (k / 5).natAbs := by omega
              have hsq' : ((k / 5).natAbs : ℤ) ^ 2 = (k / 5) ^ 2 := Int.natAbs_sq _
              nlinarith
            exact hnot (k / 5) (by omega) (by omega)
          · omega
          · omega
        push_cast at hne ⊢
        simp [hne]
      · intro m _
        have hsq : (5 * m) ^ 2 = ((5 * 5 * q : ℕ) : ℤ) ↔ m ^ 2 = (q : ℤ) := by
          push_cast; constructor <;> intro h <;> nlinarith
        have hsgn : sgn (5 * m) = sgn m := by
          simp only [sgn]
          have : (5 * m) % 2 = 0 ↔ m % 2 = 0 := by omega
          simp [this]
        push_cast at hsq ⊢
        simp [hsq, hsgn]
    · rw [if_neg h25]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : k ^ 2 ≠ (n : ℤ) := by
        intro hsq
        have hm5 : k ^ 2 % 5 = 0 := by omega
        rcases int_sq_mod_five k with ⟨hk0, _⟩ | ⟨_, h1⟩ | ⟨_, h4⟩
        · have : 5 * 5 ∣ n := ⟨(k / 5).natAbs ^ 2, by
            have h1 : k = 5 * (k / 5) := by omega
            have h2 : (k / 5) ^ 2 = ((k / 5).natAbs : ℤ) ^ 2 := (Int.natAbs_sq _).symm
            zify
            rw [← hsq]
            conv_lhs => rw [h1, mul_pow, h2]
            rw [Int.natCast_natAbs]
            ring⟩
          exact h25 this
        · omega
        · omega
      simp [hne]
  · have h5 : ¬ (5 * 5 ∣ n) := by omega
    have hn1 : 1 ≤ n ∧ 5 ∣ (n - 1) := ⟨by omega, by omega⟩
    have hn4 : ¬ (4 ≤ n ∧ 5 ∣ (n - 4)) := by omega
    rw [if_neg h5, if_pos hn1, if_neg hn4, mul_zero, zero_sub, add_zero]
    set q := (n - 1) / 5
    have hnq : n = 5 * q + 1 := by omega
    have hsplit : (∑ k ∈ Finset.Icc (-(n : ℤ)) n, if k ^ 2 = (n : ℤ) then sgn k else 0) =
        (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (· % 5 = 1),
          if k ^ 2 = (n : ℤ) then sgn k else 0) +
        (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (· % 5 = 4),
          if k ^ 2 = (n : ℤ) then sgn k else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(n : ℤ)) n) (· % 5 = 1)]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : k % 5 = 1 <;> by_cases h4 : k % 5 = 4 <;> simp [h1, h4]
      intro hsq
      have hm5 : k ^ 2 % 5 = 1 := by omega
      rcases int_sq_mod_five k with ⟨_, h0⟩ | ⟨hk14, _⟩ | ⟨_, h4'⟩ <;> omega
    rw [hsplit]
    have hpart1 : (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (· % 5 = 1),
        if k ^ 2 = (n : ℤ) then sgn k else 0) = -coeff q Xtheta := by
      dsimp only [Xtheta]
      rw [coeff_theta5_eq (Or.inl rfl) q q le_rfl, ← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_of_injOn (fun m => 5 * m + 1) ?_ ?_ ?_ ?_
      · intro m1 _ m2 _ heq; dsimp only at heq; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        omega
      · intro k hk hnot
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_image,
          not_exists, not_and] at hk hnot
        have hne : k ^ 2 ≠ (n : ℤ) := by
          intro hsq
          have hkq : ((k - 1) / 5).natAbs ≤ q := by
            have hk5 : k = 5 * ((k - 1) / 5) + 1 := by omega
            have hq1 : 5 * ((k - 1) / 5) ^ 2 + 2 * ((k - 1) / 5) = (q : ℤ) := by
              rw [hk5, hnq] at hsq; push_cast at hsq; linarith
            by_contra hlt
            have hlt' : (q : ℤ) + 1 ≤ ((k - 1) / 5).natAbs := by omega
            have hsq' : (((k - 1) / 5).natAbs : ℤ) ^ 2 = ((k - 1) / 5) ^ 2 := Int.natAbs_sq _
            have := neg_abs_le ((k - 1) / 5); have := le_abs_self ((k - 1) / 5)
            nlinarith [Int.natCast_natAbs ((k - 1) / 5)]
          exact hnot ((k - 1) / 5) (by omega) (by omega)
        simp [hne]
      · intro m _
        have heq : (5 * m + 1) ^ 2 = (n : ℤ) ↔ 5 * m ^ 2 + 2 * m = (q : ℤ) := by
          rw [hnq]; push_cast; constructor <;> intro h <;> linarith
        have hsgn : sgn (5 * m + 1) = -sgn m := by
          simp only [sgn]
          have hpar : (5 * m + 1) % 2 = 0 ↔ m % 2 ≠ 0 := by omega
          by_cases ha : (5 * m + 1) % 2 = 0
          · simp [ha, hpar.mp ha]
          · have hb : m % 2 = 0 := not_not.mp (fun hbn => ha (hpar.mpr hbn))
            simp [ha, hb]
        simp only [heq, hsgn]
        split_ifs <;> ring
    have hpart4 : (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (· % 5 = 4),
        if k ^ 2 = (n : ℤ) then sgn k else 0) = -coeff q Xtheta := by
      dsimp only [Xtheta]
      rw [coeff_theta5_eq (Or.inl rfl) q q le_rfl, ← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_of_injOn (fun m => -(5 * m + 1)) ?_ ?_ ?_ ?_
      · intro m1 _ m2 _ heq; dsimp only at heq; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        omega
      · intro k hk hnot
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_image,
          not_exists, not_and] at hk hnot
        have hne : k ^ 2 ≠ (n : ℤ) := by
          intro hsq
          have hkq : ((-k - 1) / 5).natAbs ≤ q := by
            have hk5 : k = -(5 * ((-k - 1) / 5) + 1) := by omega
            have hq1 : 5 * ((-k - 1) / 5) ^ 2 + 2 * ((-k - 1) / 5) = (q : ℤ) := by
              rw [hk5, hnq] at hsq; push_cast at hsq; linarith
            by_contra hlt
            have hlt' : (q : ℤ) + 1 ≤ ((-k - 1) / 5).natAbs := by omega
            have hsq' : (((-k - 1) / 5).natAbs : ℤ) ^ 2 = ((-k - 1) / 5) ^ 2 := Int.natAbs_sq _
            have := neg_abs_le ((-k - 1) / 5); have := le_abs_self ((-k - 1) / 5)
            nlinarith [Int.natCast_natAbs ((-k - 1) / 5)]
          exact hnot ((-k - 1) / 5) (by omega) (by omega)
        simp [hne]
      · intro m _
        have heq : (-(5 * m + 1)) ^ 2 = (n : ℤ) ↔ 5 * m ^ 2 + 2 * m = (q : ℤ) := by
          rw [hnq]; push_cast; constructor <;> intro h <;> linarith
        have hsgn : sgn (-(5 * m + 1)) = -sgn m := by
          rw [sgn_neg]
          simp only [sgn]
          have hpar : (5 * m + 1) % 2 = 0 ↔ m % 2 ≠ 0 := by omega
          by_cases ha : (5 * m + 1) % 2 = 0
          · simp [ha, hpar.mp ha]
          · have hb : m % 2 = 0 := not_not.mp (fun hbn => ha (hpar.mpr hbn))
            simp [ha, hb]
        simp only [heq, hsgn]
        split_ifs <;> ring
    rw [hpart1, hpart4]
    ring
  · have h5 : ¬ (5 * 5 ∣ n) := by omega
    have hn1 : ¬ (1 ≤ n ∧ 5 ∣ (n - 1)) := by omega
    have hn4 : ¬ (4 ≤ n ∧ 5 ∣ (n - 4)) := by omega
    rw [if_neg h5, if_neg hn1, if_neg hn4]
    simp only [mul_zero, sub_zero, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k ^ 2 ≠ (n : ℤ) := by
      intro hsq
      have hm5 : k ^ 2 % 5 = 2 := by omega
      rcases int_sq_mod_five k with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h4⟩ <;> omega
    simp [hne]
  · have h5 : ¬ (5 * 5 ∣ n) := by omega
    have hn1 : ¬ (1 ≤ n ∧ 5 ∣ (n - 1)) := by omega
    have hn4 : ¬ (4 ≤ n ∧ 5 ∣ (n - 4)) := by omega
    rw [if_neg h5, if_neg hn1, if_neg hn4]
    simp only [mul_zero, sub_zero, add_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : k ^ 2 ≠ (n : ℤ) := by
      intro hsq
      have hm5 : k ^ 2 % 5 = 3 := by omega
      rcases int_sq_mod_five k with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h4⟩ <;> omega
    simp [hne]
  · have h5 : ¬ (5 * 5 ∣ n) := by omega
    have hn1 : ¬ (1 ≤ n ∧ 5 ∣ (n - 1)) := by omega
    have hn4 : 4 ≤ n ∧ 5 ∣ (n - 4) := ⟨by omega, by omega⟩
    rw [if_neg h5, if_neg hn1, if_pos hn4, mul_zero, sub_zero, zero_add]
    set q := (n - 4) / 5
    have hnq : n = 5 * q + 4 := by omega
    have hsplit : (∑ k ∈ Finset.Icc (-(n : ℤ)) n, if k ^ 2 = (n : ℤ) then sgn k else 0) =
        (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (· % 5 = 2),
          if k ^ 2 = (n : ℤ) then sgn k else 0) +
        (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (· % 5 = 3),
          if k ^ 2 = (n : ℤ) then sgn k else 0) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc (-(n : ℤ)) n) (· % 5 = 2)]
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h2 : k % 5 = 2 <;> by_cases h3 : k % 5 = 3 <;> simp [h2, h3]
      intro hsq
      have hm5 : k ^ 2 % 5 = 4 := by omega
      rcases int_sq_mod_five k with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨hk23, _⟩ <;> omega
    rw [hsplit]
    have hpart2 : (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (· % 5 = 2),
        if k ^ 2 = (n : ℤ) then sgn k else 0) = coeff q Ytheta := by
      dsimp only [Ytheta]
      rw [coeff_theta5_eq (Or.inr rfl) q q le_rfl]
      symm
      refine Finset.sum_of_injOn (fun m => 5 * m + 2) ?_ ?_ ?_ ?_
      · intro m1 _ m2 _ heq; dsimp only at heq; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        omega
      · intro k hk hnot
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_image,
          not_exists, not_and] at hk hnot
        have hne : k ^ 2 ≠ (n : ℤ) := by
          intro hsq
          have hkq : ((k - 2) / 5).natAbs ≤ q := by
            have hk5 : k = 5 * ((k - 2) / 5) + 2 := by omega
            have hq1 : 5 * ((k - 2) / 5) ^ 2 + 4 * ((k - 2) / 5) = (q : ℤ) := by
              rw [hk5, hnq] at hsq; push_cast at hsq; linarith
            by_contra hlt
            have hlt' : (q : ℤ) + 1 ≤ ((k - 2) / 5).natAbs := by omega
            have hsq' : (((k - 2) / 5).natAbs : ℤ) ^ 2 = ((k - 2) / 5) ^ 2 := Int.natAbs_sq _
            have := neg_abs_le ((k - 2) / 5); have := le_abs_self ((k - 2) / 5)
            nlinarith [Int.natCast_natAbs ((k - 2) / 5)]
          exact hnot ((k - 2) / 5) (by omega) (by omega)
        simp [hne]
      · intro m _
        have heq : (5 * m + 2) ^ 2 = (n : ℤ) ↔ 5 * m ^ 2 + 4 * m = (q : ℤ) := by
          rw [hnq]; push_cast; constructor <;> intro h <;> linarith
        have hsgn : sgn (5 * m + 2) = sgn m := sgn_eq_of_par (by omega)
        simp only [heq, hsgn]
    have hpart3 : (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).filter (· % 5 = 3),
        if k ^ 2 = (n : ℤ) then sgn k else 0) = coeff q Ytheta := by
      dsimp only [Ytheta]
      rw [coeff_theta5_eq (Or.inr rfl) q q le_rfl]
      symm
      refine Finset.sum_of_injOn (fun m => -(5 * m + 2)) ?_ ?_ ?_ ?_
      · intro m1 _ m2 _ heq; dsimp only at heq; omega
      · intro m hm
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        omega
      · intro k hk hnot
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_image,
          not_exists, not_and] at hk hnot
        have hne : k ^ 2 ≠ (n : ℤ) := by
          intro hsq
          have hkq : ((-k - 2) / 5).natAbs ≤ q := by
            have hk5 : k = -(5 * ((-k - 2) / 5) + 2) := by omega
            have hq1 : 5 * ((-k - 2) / 5) ^ 2 + 4 * ((-k - 2) / 5) = (q : ℤ) := by
              rw [hk5, hnq] at hsq; push_cast at hsq; linarith
            by_contra hlt
            have hlt' : (q : ℤ) + 1 ≤ ((-k - 2) / 5).natAbs := by omega
            have hsq' : (((-k - 2) / 5).natAbs : ℤ) ^ 2 = ((-k - 2) / 5) ^ 2 := Int.natAbs_sq _
            have := neg_abs_le ((-k - 2) / 5); have := le_abs_self ((-k - 2) / 5)
            nlinarith [Int.natCast_natAbs ((-k - 2) / 5)]
          exact hnot ((-k - 2) / 5) (by omega) (by omega)
        simp [hne]
      · intro m _
        have heq : (-(5 * m + 2)) ^ 2 = (n : ℤ) ↔ 5 * m ^ 2 + 4 * m = (q : ℤ) := by
          rw [hnq]; push_cast; constructor <;> intro h <;> linarith
        have hsgn : sgn (-(5 * m + 2)) = sgn m := sgn_eq_of_par (by omega)
        simp only [heq, hsgn]
    rw [hpart2, hpart3]
    ring

-- Helper for double sums of 1D theta series products

private lemma coeff_theta_mul_theta {F G : PowerSeries ℚ} {Q1 Q2 : ℤ → ℤ} {n M : ℕ}
    (hQ1_nn : ∀ k : ℤ, 0 ≤ Q1 k) (hQ2_nn : ∀ l : ℤ, 0 ≤ Q2 l)
    (hF : ∀ m ≤ n, coeff m F = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, if Q1 k = (m : ℤ) then sgn k else 0)
    (hG : ∀ m ≤ n, coeff m G = ∑ l ∈ Finset.Icc (-(M : ℤ)) M, if Q2 l = (m : ℤ) then sgn l else 0) :
    coeff n (F * G) =
      ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
        if Q1 p.1 + Q2 p.2 = (n : ℤ) then sgn (p.1 + p.2) else 0 := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      coeff ij.1 F * coeff ij.2 G =
        ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
          if Q1 p.1 = (ij.1 : ℤ) ∧ Q2 p.2 = (ij.2 : ℤ) then sgn (p.1 + p.2) else 0 := by
    intro ij hij
    have hij_le := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hF ij.1 (by omega), hG ij.2 (by omega), Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sgn_add]
    by_cases h1 : Q1 p.1 = (ij.1 : ℤ) <;> by_cases h2 : Q2 p.2 = (ij.2 : ℤ) <;>
      simp [h1, h2, mul_comm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hsum : Q1 p.1 + Q2 p.2 = (n : ℤ)
  · rw [if_pos hsum]
    have h1 := hQ1_nn p.1
    have h2 := hQ2_nn p.2
    have hmem : ((Q1 p.1).toNat, (Q2 p.2).toNat) ∈ Finset.HasAntidiagonal.antidiagonal n := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single ((Q1 p.1).toNat, (Q2 p.2).toNat)]
    · have ha : ((Q1 p.1).toNat : ℤ) = Q1 p.1 := by omega
      have hb : ((Q2 p.2).toNat : ℤ) = Q2 p.2 := by omega
      simp [ha, hb]
    · intro ij _ hne
      have : ¬ (Q1 p.1 = (ij.1 : ℤ) ∧ Q2 p.2 = (ij.2 : ℤ)) := by
        intro ⟨h1', h2'⟩
        apply hne
        ext <;> omega
      simp [this]
    · intro habs; exact absurd hmem habs
  · rw [if_neg hsum]
    refine Finset.sum_eq_zero fun ij hij => ?_
    have hij_sum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    have : ¬ (Q1 p.1 = (ij.1 : ℤ) ∧ Q2 p.2 = (ij.2 : ℤ)) := by omega
    simp [this]

private lemma sgn_neg_of_par {a b : ℤ} (h : a % 2 = 0 ↔ b % 2 ≠ 0) : sgn a = -sgn b := by
  simp only [sgn]
  by_cases ha : a % 2 = 0
  · simp [ha, h.mp ha]
  · have hb : b % 2 = 0 := not_not.mp (fun hbn => ha (h.mpr hbn))
    simp [ha, hb]

private lemma phi_sq_sub_phi5_sq :
    phi ^ 2 - phi5 ^ 2 = -(4 : ℚ) • ((X : PowerSeries ℚ) * Xtheta * Ytheta) := by
  ext n
  rw [map_sub, map_smul, smul_eq_mul, sq, sq]
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_mul,
      constantCoeff_phi, constantCoeff_phi5]
    have hx : coeff 0 ((X : PowerSeries ℚ) * Xtheta * Ytheta) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_zero_X_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hx]
    ring
  · set m := n - 1
    have hnm : n = m + 1 := by omega
    have hX : coeff n ((X : PowerSeries ℚ) * Xtheta * Ytheta) = coeff m (Xtheta * Ytheta) := by
      rw [mul_assoc, hnm, PowerSeries.coeff_succ_X_mul]
    rw [hX]
    set M := 5 * n + 10
    set Mab := n + 2
    have hphi2 : coeff n (phi * phi) =
        ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
          if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0 :=
      coeff_theta_mul_theta (fun k => sq_nonneg k) (fun l => sq_nonneg l)
        (fun j hj => coeff_phi_eq_large j M (by omega))
        (fun j hj => coeff_phi_eq_large j M (by omega))
    have hXY : coeff m (Xtheta * Ytheta) =
        ∑ p ∈ Finset.Icc (-(Mab : ℤ)) Mab ×ˢ Finset.Icc (-(Mab : ℤ)) Mab,
          if (5 * p.1 ^ 2 + 2 * p.1) + (5 * p.2 ^ 2 + 4 * p.2) = (m : ℤ)
          then sgn (p.1 + p.2) else 0 :=
      coeff_theta_mul_theta
        (fun k => by nlinarith [sq_nonneg k, sq_nonneg (k + 1)])
        (fun l => by
          rcases le_or_gt l (-1) with hl | hl
          · nlinarith
          · rcases le_or_gt 1 l with hl1 | hl1
            · nlinarith
            · have : l = 0 := by omega
              subst this; norm_num)
        (fun j hj => coeff_theta5_eq (Or.inl rfl) j Mab (by omega))
        (fun j hj => coeff_theta5_eq (Or.inr rfl) j Mab (by omega))
    have hphi5_sq : coeff n (phi5 * phi5) =
        if 5 ∣ n then coeff (n / 5) (phi * phi) else 0 := by
      rw [phi5_eq_substPow, ← map_mul, coeff_substPow (by omega)]
    have hcoset0 : coeff n (phi5 * phi5) =
        ∑ p ∈ (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).filter
          (fun p => (p.1 + 2 * p.2) % 5 = 0),
          if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0 := by
      by_cases h5 : 5 ∣ n
      · rw [hphi5_sq, if_pos h5]
        rcases h5 with ⟨q, rfl⟩
        rw [Nat.mul_div_cancel_left q (by omega)]
        set Mq := q + 2
        have hq_sum : coeff q (phi * phi) =
            ∑ p ∈ Finset.Icc (-(Mq : ℤ)) Mq ×ˢ Finset.Icc (-(Mq : ℤ)) Mq,
              if p.1 ^ 2 + p.2 ^ 2 = (q : ℤ) then sgn (p.1 + p.2) else 0 :=
          coeff_theta_mul_theta (fun k => sq_nonneg k) (fun l => sq_nonneg l)
            (fun j hj => coeff_phi_eq_large j Mq (by omega))
            (fun j hj => coeff_phi_eq_large j Mq (by omega))
        rw [hq_sum]
        refine Finset.sum_of_injOn (fun p => (p.1 + 2 * p.2, 2 * p.1 - p.2)) ?_ ?_ ?_ ?_
        · intro p1 _ p2 _ heq
          simp only [Prod.mk.injEq] at heq
          ext <;> omega
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at hp ⊢
          have hmod5 : (p.1 + 2 * p.2 + 2 * (2 * p.1 - p.2)) % 5 = 0 := by
            have : (p.1 + 2 * p.2) + 2 * (2 * p.1 - p.2) = 5 * p.1 := by ring
            rw [this]; omega
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hmod5⟩
        · intro kl hkl hnot
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
            Set.mem_image, Prod.exists, not_exists, not_and] at hkl hnot
          have hne : kl.1 ^ 2 + kl.2 ^ 2 ≠ ((5 * q : ℕ) : ℤ) := by
            intro hsq
            have ha_le : ((kl.1 + 2 * kl.2) / 5).natAbs ≤ q := by
              have h3 : (kl.1 + 2 * kl.2) ^ 2 ≤ 5 * (kl.1 ^ 2 + kl.2 ^ 2) := by
                nlinarith [sq_nonneg (2 * kl.1 - kl.2)]
              have hdiv : kl.1 + 2 * kl.2 = 5 * ((kl.1 + 2 * kl.2) / 5) := by omega
              rw [hdiv, hsq] at h3
              push_cast at h3
              have hq1 : ((kl.1 + 2 * kl.2) / 5) ^ 2 ≤ (q : ℤ) := by nlinarith
              by_contra hlt
              have hlt' : (q : ℤ) + 1 ≤ ((kl.1 + 2 * kl.2) / 5).natAbs := by omega
              have hsq_a : (((kl.1 + 2 * kl.2) / 5).natAbs : ℤ) ^ 2 =
                  ((kl.1 + 2 * kl.2) / 5) ^ 2 := Int.natAbs_sq _
              nlinarith
            have hb_le : ((2 * kl.1 - kl.2) / 5).natAbs ≤ q := by
              have h3 : (2 * kl.1 - kl.2) ^ 2 ≤ 5 * (kl.1 ^ 2 + kl.2 ^ 2) := by
                nlinarith [sq_nonneg (kl.1 + 2 * kl.2)]
              have hdiv5 : (2 * kl.1 - kl.2) % 5 = 0 := by omega
              have hdiv : 2 * kl.1 - kl.2 = 5 * ((2 * kl.1 - kl.2) / 5) := by omega
              rw [hdiv, hsq] at h3
              push_cast at h3
              have hq1 : ((2 * kl.1 - kl.2) / 5) ^ 2 ≤ (q : ℤ) := by nlinarith
              by_contra hlt
              have hlt' : (q : ℤ) + 1 ≤ ((2 * kl.1 - kl.2) / 5).natAbs := by omega
              have hsq_b : (((2 * kl.1 - kl.2) / 5).natAbs : ℤ) ^ 2 =
                  ((2 * kl.1 - kl.2) / 5) ^ 2 := Int.natAbs_sq _
              nlinarith
            apply hnot ((kl.1 + 2 * kl.2) / 5) ((2 * kl.1 - kl.2) / 5)
            · constructor <;> omega
            · ext <;> dsimp <;> omega
          push_cast at hne ⊢
          simp [hne]
        · intro p _
          have heq : (p.1 + 2 * p.2) ^ 2 + (2 * p.1 - p.2) ^ 2 = ((5 * q : ℕ) : ℤ) ↔
              p.1 ^ 2 + p.2 ^ 2 = (q : ℤ) := by
            push_cast; constructor <;> intro h <;> linarith
          have hsgn : sgn ((p.1 + 2 * p.2) + (2 * p.1 - p.2)) = sgn (p.1 + p.2) := by
            simp only [sgn]
            have : ((p.1 + 2 * p.2) + (2 * p.1 - p.2)) % 2 = 0 ↔ (p.1 + p.2) % 2 = 0 := by omega
            simp [this]
          push_cast at heq ⊢
          simp [heq, hsgn]
      · rw [hphi5_sq, if_neg h5]
        symm
        refine Finset.sum_eq_zero fun kl hkl => ?_
        have hmod : (kl.1 + 2 * kl.2) % 5 = 0 := (Finset.mem_filter.mp hkl).2
        have hne : kl.1 ^ 2 + kl.2 ^ 2 ≠ (n : ℤ) := by
          intro hsq
          have h1 : (kl.1 + 2 * kl.2) ^ 2 + (2 * kl.1 - kl.2) ^ 2 = 5 * (kl.1 ^ 2 + kl.2 ^ 2) := by
            ring
          have h2 : (2 * kl.1 - kl.2) % 5 = 0 := by omega
          have h5' : 5 ∣ (kl.1 ^ 2 + kl.2 ^ 2) := by
            refine ⟨((kl.1 + 2 * kl.2) / 5) ^ 2 + ((2 * kl.1 - kl.2) / 5) ^ 2, ?_⟩
            have hd1 : kl.1 + 2 * kl.2 = 5 * ((kl.1 + 2 * kl.2) / 5) := by omega
            have hd2 : 2 * kl.1 - kl.2 = 5 * ((2 * kl.1 - kl.2) / 5) := by omega
            rw [hd1, hd2] at h1
            linarith [show (5 * ((kl.1 + 2 * kl.2) / 5)) ^ 2 =
                25 * ((kl.1 + 2 * kl.2) / 5) ^ 2 by ring,
              show (5 * ((2 * kl.1 - kl.2) / 5)) ^ 2 =
                25 * ((2 * kl.1 - kl.2) / 5) ^ 2 by ring]
          have h5n : 5 ∣ n := Int.natCast_dvd_natCast.mp (by rw [← hsq]; exact h5')
          exact h5 h5n
        simp [hne]
    have hcoset_r (r : ℤ) (hr : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4) :
        (∑ p ∈ (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).filter
          (fun p => (p.1 + 2 * p.2) % 5 = r),
          if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0) = -coeff m (Xtheta * Ytheta) := by
      rw [hXY, ← Finset.sum_neg_distrib]
      symm
      let f_map : ℤ × ℤ → ℤ × ℤ :=
        if r = 1 then fun p => (p.1 + 2 * p.2 + 1, 2 * p.1 - p.2)
        else if r = 2 then fun p => (-2 * p.1 + p.2, p.1 + 2 * p.2 + 1)
        else if r = 3 then fun p => (2 * p.1 - p.2, -p.1 - 2 * p.2 - 1)
        else fun p => (-p.1 - 2 * p.2 - 1, -2 * p.1 + p.2)
      refine Finset.sum_of_injOn f_map ?_ ?_ ?_ ?_
      · intro p1 _ p2 _ heq
        rcases hr with rfl | rfl | rfl | rfl <;>
          norm_num [f_map] at heq <;> ext <;> omega
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        rcases hr with rfl | rfl | rfl | rfl <;>
          norm_num [f_map] <;>
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · intro kl hkl hnot
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_image, Prod.exists, not_exists, not_and] at hkl hnot
        have hne : kl.1 ^ 2 + kl.2 ^ 2 ≠ (n : ℤ) := by
          intro hsq
          have hk1 : kl.1.natAbs ≤ n := by
            have : (kl.1.natAbs : ℤ) ≤ n := by nlinarith [Int.natAbs_sq kl.1, sq_nonneg kl.2]
            exact_mod_cast this
          have hk2 : kl.2.natAbs ≤ n := by
            have : (kl.2.natAbs : ℤ) ≤ n := by nlinarith [Int.natAbs_sq kl.2, sq_nonneg kl.1]
            exact_mod_cast this
          rcases hr with rfl | rfl | rfl | rfl
          · apply hnot (((kl.1 - 1) + 2 * kl.2) / 5) ((2 * (kl.1 - 1) - kl.2) / 5)
            · constructor <;> omega
            · norm_num [f_map]; ext <;> omega
          · apply hnot (((-2 * kl.1 + (kl.2 - 1))) / 5) ((kl.1 + 2 * (kl.2 - 1)) / 5)
            · constructor <;> omega
            · norm_num [f_map]; ext <;> omega
          · apply hnot ((2 * kl.1 - (kl.2 + 1)) / 5) ((-kl.1 - 2 * (kl.2 + 1)) / 5)
            · constructor <;> omega
            · norm_num [f_map]; ext <;> omega
          · apply hnot (((-kl.1 - 1) - 2 * kl.2) / 5) ((-2 * (kl.1 + 1) + kl.2) / 5)
            · constructor <;> omega
            · norm_num [f_map]; ext <;> omega
        simp [hne]
      · intro p _
        have h12 : (2 : ℤ) ≠ 1 := by norm_num
        have h13 : (3 : ℤ) ≠ 1 := by norm_num
        have h23 : (3 : ℤ) ≠ 2 := by norm_num
        have h14 : (4 : ℤ) ≠ 1 := by norm_num
        have h24 : (4 : ℤ) ≠ 2 := by norm_num
        have h34 : (4 : ℤ) ≠ 3 := by norm_num
        have heq : (f_map p).1 ^ 2 + (f_map p).2 ^ 2 = (n : ℤ) ↔
            (5 * p.1 ^ 2 + 2 * p.1) + (5 * p.2 ^ 2 + 4 * p.2) = (m : ℤ) := by
          rcases hr with rfl | rfl | rfl | rfl <;>
            simp only [f_map, h12, h13, h23, h14, h24, h34, ↓reduceIte] <;>
            rw [hnm] <;> push_cast <;> constructor <;> intro h <;> linarith
        have hsgn : sgn ((f_map p).1 + (f_map p).2) = -sgn (p.1 + p.2) := by
          rcases hr with rfl | rfl | rfl | rfl <;>
            simp only [f_map, h12, h13, h23, h14, h24, h34, ↓reduceIte] <;>
            exact sgn_neg_of_par (by omega)
        by_cases hp : (5 * p.1 ^ 2 + 2 * p.1) + (5 * p.2 ^ 2 + 4 * p.2) = (m : ℤ)
        · rw [if_pos hp, if_pos (heq.mpr hp), hsgn]
        · rw [if_neg hp, if_neg (mt heq.mp hp)]; ring
    set Box := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
    have hsplit5 : (∑ p ∈ Box, if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0) =
        (∑ p ∈ Box.filter (fun p => (p.1 + 2 * p.2) % 5 = 0),
          if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0) +
        (∑ p ∈ Box.filter (fun p => (p.1 + 2 * p.2) % 5 = 1),
          if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0) +
        (∑ p ∈ Box.filter (fun p => (p.1 + 2 * p.2) % 5 = 2),
          if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0) +
        (∑ p ∈ Box.filter (fun p => (p.1 + 2 * p.2) % 5 = 3),
          if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0) +
        (∑ p ∈ Box.filter (fun p => (p.1 + 2 * p.2) % 5 = 4),
          if p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) then sgn (p.1 + p.2) else 0) := by
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hr5 : (p.1 + 2 * p.2) % 5 = 0 ∨ (p.1 + 2 * p.2) % 5 = 1 ∨
          (p.1 + 2 * p.2) % 5 = 2 ∨ (p.1 + 2 * p.2) % 5 = 3 ∨ (p.1 + 2 * p.2) % 5 = 4 := by omega
      rcases hr5 with h | h | h | h | h
      · have h1 : (p.1 + 2 * p.2) % 5 ≠ 1 := by omega
        have h2 : (p.1 + 2 * p.2) % 5 ≠ 2 := by omega
        have h3 : (p.1 + 2 * p.2) % 5 ≠ 3 := by omega
        have h4 : (p.1 + 2 * p.2) % 5 ≠ 4 := by omega
        rw [if_pos h, if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
      · have h0 : (p.1 + 2 * p.2) % 5 ≠ 0 := by omega
        have h2 : (p.1 + 2 * p.2) % 5 ≠ 2 := by omega
        have h3 : (p.1 + 2 * p.2) % 5 ≠ 3 := by omega
        have h4 : (p.1 + 2 * p.2) % 5 ≠ 4 := by omega
        rw [if_neg h0, if_pos h, if_neg h2, if_neg h3, if_neg h4]; ring
      · have h0 : (p.1 + 2 * p.2) % 5 ≠ 0 := by omega
        have h1 : (p.1 + 2 * p.2) % 5 ≠ 1 := by omega
        have h3 : (p.1 + 2 * p.2) % 5 ≠ 3 := by omega
        have h4 : (p.1 + 2 * p.2) % 5 ≠ 4 := by omega
        rw [if_neg h0, if_neg h1, if_pos h, if_neg h3, if_neg h4]; ring
      · have h0 : (p.1 + 2 * p.2) % 5 ≠ 0 := by omega
        have h1 : (p.1 + 2 * p.2) % 5 ≠ 1 := by omega
        have h2 : (p.1 + 2 * p.2) % 5 ≠ 2 := by omega
        have h4 : (p.1 + 2 * p.2) % 5 ≠ 4 := by omega
        rw [if_neg h0, if_neg h1, if_neg h2, if_pos h, if_neg h4]; ring
      · have h0 : (p.1 + 2 * p.2) % 5 ≠ 0 := by omega
        have h1 : (p.1 + 2 * p.2) % 5 ≠ 1 := by omega
        have h2 : (p.1 + 2 * p.2) % 5 ≠ 2 := by omega
        have h3 : (p.1 + 2 * p.2) % 5 ≠ 3 := by omega
        rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h]; ring
    rw [hphi2, hsplit5, ← hcoset0, hcoset_r 1 (Or.inl rfl), hcoset_r 2 (Or.inr (Or.inl rfl)),
      hcoset_r 3 (Or.inr (Or.inr (Or.inl rfl))), hcoset_r 4 (Or.inr (Or.inr (Or.inr rfl)))]
    ring

private def Qhalf (c k : ℤ) : ℤ := (k * (5 * k + c)) / 2

private lemma Qhalf_mul_two {c : ℤ} (hc : c = 1 ∨ c = 3) (k : ℤ) :
    2 * Qhalf c k = k * (5 * k + c) := by
  have heven : k * (5 * k + c) % 2 = 0 := by
    rcases hc with rfl | rfl
    · rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have : (t + t) * (5 * (t + t) + 1) = 2 * (t * (10 * t + 1)) := by ring
        rw [this]; omega
      · have : (2 * t + 1) * (5 * (2 * t + 1) + 1) = 2 * ((2 * t + 1) * (5 * t + 3)) := by ring
        rw [this]; omega
    · rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have : (t + t) * (5 * (t + t) + 3) = 2 * (t * (10 * t + 3)) := by ring
        rw [this]; omega
      · have : (2 * t + 1) * (5 * (2 * t + 1) + 3) = 2 * ((2 * t + 1) * (5 * t + 4)) := by ring
        rw [this]; omega
  dsimp [Qhalf]
  omega

private lemma Qhalf_nn {c : ℤ} (hc : c = 1 ∨ c = 3) (k : ℤ) : 0 ≤ Qhalf c k := by
  have h2 := Qhalf_mul_two hc k
  have h0 : 0 ≤ k * (5 * k + c) := by
    rcases hc with rfl | rfl <;>
    · rcases le_or_gt k (-1) with hk | hk
      · nlinarith
      · rcases le_or_gt 1 k with hk1 | hk1
        · nlinarith
        · have : k = 0 := by omega
          subst this; norm_num
  omega

private lemma coeff_thetaHalf_mul {c1 c2 : ℤ} (hc1 : c1 = 1 ∨ c1 = 3) (hc2 : c2 = 1 ∨ c2 = 3)
    (n M : ℕ) (hM : n ≤ M) :
    coeff n (thetaHalf c1 * thetaHalf c2) =
      ∑ p ∈ Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M,
        if p.1 * (5 * p.1 + c1) + p.2 * (5 * p.2 + c2) = 2 * (n : ℤ)
        then sgn (p.1 + p.2) else 0 := by
  have h := coeff_theta_mul_theta (n := n) (M := M) (Qhalf_nn hc1) (Qhalf_nn hc2)
    (fun j hj => by
      rw [coeff_thetaHalf_eq hc1 j M (by omega)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have heq : Qhalf c1 k = (j : ℤ) ↔ k * (5 * k + c1) = 2 * (j : ℤ) := by
        have h2 := Qhalf_mul_two hc1 k; omega
      simp [heq])
    (fun j hj => by
      rw [coeff_thetaHalf_eq hc2 j M (by omega)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have heq : Qhalf c2 l = (j : ℤ) ↔ l * (5 * l + c2) = 2 * (j : ℤ) := by
        have h2 := Qhalf_mul_two hc2 l; omega
      simp [heq])
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  have heq : Qhalf c1 p.1 + Qhalf c2 p.2 = (n : ℤ) ↔
      p.1 * (5 * p.1 + c1) + p.2 * (5 * p.2 + c2) = 2 * (n : ℤ) := by
    have h1 := Qhalf_mul_two hc1 p.1
    have h2 := Qhalf_mul_two hc2 p.2
    omega
  simp [heq]

private lemma bound_thetaHalf_pair {c1 c2 : ℤ} (hc1 : c1 = 1 ∨ c1 = 3) (hc2 : c2 = 1 ∨ c2 = 3)
    {a b : ℤ} {q : ℕ} (h : a * (5 * a + c1) + b * (5 * b + c2) = 2 * (q : ℤ)) :
    a.natAbs ≤ q + 3 ∧ b.natAbs ≤ q + 3 := by
  have ha0 : 0 ≤ a * (5 * a + c1) := by
    have := Qhalf_mul_two hc1 a; have := Qhalf_nn hc1 a; omega
  have hb0 : 0 ≤ b * (5 * b + c2) := by
    have := Qhalf_mul_two hc2 b; have := Qhalf_nn hc2 b; omega
  constructor
  · by_contra ha
    have ha1 : (q : ℤ) + 4 ≤ a.natAbs := by omega
    have hsq : a ^ 2 = (a.natAbs : ℤ) ^ 2 := (Int.natAbs_sq a).symm
    have h1 : a * (5 * a + c1) ≥ 5 * (a.natAbs : ℤ) ^ 2 - 3 * (a.natAbs : ℤ) := by
      rcases hc1 with rfl | rfl <;>
        have := neg_abs_le a <;> have := le_abs_self a <;>
        nlinarith [Int.natCast_natAbs a]
    nlinarith
  · by_contra hb
    have hb1 : (q : ℤ) + 4 ≤ b.natAbs := by omega
    have hsq : b ^ 2 = (b.natAbs : ℤ) ^ 2 := (Int.natAbs_sq b).symm
    have h1 : b * (5 * b + c2) ≥ 5 * (b.natAbs : ℤ) ^ 2 - 3 * (b.natAbs : ℤ) := by
      rcases hc2 with rfl | rfl <;>
        have := neg_abs_le b <;> have := le_abs_self b <;>
        nlinarith [Int.natCast_natAbs b]
    nlinarith

private lemma Aser_mul_Bser_dissection :
    Aser * Bser = (substPow 5 (by omega) Bser) ^ 2 -
      (X : PowerSeries ℚ) * substPow 5 (by omega) (Aser * Bser) -
      (X : PowerSeries ℚ) ^ 2 * (substPow 5 (by omega) Aser) ^ 2 := by
  ext n
  have hB2 : coeff n ((substPow 5 (by omega) Bser) ^ 2) =
      if 5 ∣ n then coeff (n / 5) (Bser * Bser) else 0 := by
    rw [sq, ← map_mul, coeff_substPow (by omega)]
  have hAB1 : coeff n ((X : PowerSeries ℚ) * substPow 5 (by omega) (Aser * Bser)) =
      if 1 ≤ n ∧ 5 ∣ (n - 1) then coeff ((n - 1) / 5) (Aser * Bser) else 0 := by
    rw [show (X : PowerSeries ℚ) = (X : PowerSeries ℚ) ^ 1 from (pow_one _).symm,
      PowerSeries.coeff_X_pow_mul']
    by_cases h1 : 1 ≤ n
    · rw [if_pos h1, coeff_substPow (by omega)]
      by_cases h5 : 5 ∣ (n - 1) <;> simp [h1, h5]
    · simp [h1]
  have hA2 : coeff n ((X : PowerSeries ℚ) ^ 2 * (substPow 5 (by omega) Aser) ^ 2) =
      if 2 ≤ n ∧ 5 ∣ (n - 2) then coeff ((n - 2) / 5) (Aser * Aser) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul', sq, ← map_mul]
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, coeff_substPow (by omega)]
      by_cases h5 : 5 ∣ (n - 2) <;> simp [h2, h5]
    · simp [h2]
  rw [map_sub, map_sub, hB2, hAB1, hA2, Aser_eq_thetaHalf, Bser_eq_thetaHalf]
  set M := 5 * n + 15
  set Box := Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M
  have hLHS : coeff n (thetaHalf 3 * thetaHalf 1) =
      ∑ p ∈ Box,
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ)
        then sgn (p.1 + p.2) else 0 :=
    coeff_thetaHalf_mul (Or.inr rfl) (Or.inl rfl) n M (by omega)
  have hbound_kl : ∀ k l : ℤ, k * (5 * k + 3) + l * (5 * l + 1) = 2 * (n : ℤ) →
      k.natAbs ≤ n + 2 ∧ l.natAbs ≤ n + 2 := by
    intro k l hkl
    have hk0 : 0 ≤ k * (5 * k + 3) := by
      have := Qhalf_mul_two (Or.inr rfl) k; have := Qhalf_nn (Or.inr rfl) k; omega
    have hl0 : 0 ≤ l * (5 * l + 1) := by
      have := Qhalf_mul_two (Or.inl rfl) l; have := Qhalf_nn (Or.inl rfl) l; omega
    constructor
    · by_contra hk
      have hk1 : (n : ℤ) + 3 ≤ k.natAbs := by omega
      have hsq : k ^ 2 = (k.natAbs : ℤ) ^ 2 := (Int.natAbs_sq k).symm
      have h1 : k * (5 * k + 3) ≥ 5 * (k.natAbs : ℤ) ^ 2 - 3 * (k.natAbs : ℤ) := by
        have := neg_abs_le k; have := le_abs_self k
        nlinarith [Int.natCast_natAbs k]
      nlinarith
    · by_contra hl
      have hl1 : (n : ℤ) + 3 ≤ l.natAbs := by omega
      have hsq : l ^ 2 = (l.natAbs : ℤ) ^ 2 := (Int.natAbs_sq l).symm
      have h1 : l * (5 * l + 1) ≥ 5 * (l.natAbs : ℤ) ^ 2 - (l.natAbs : ℤ) := by
        have := neg_abs_le l; have := le_abs_self l
        nlinarith [Int.natCast_natAbs l]
      nlinarith
  have hcoset0 :
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 0),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) =
      if 5 ∣ n then coeff (n / 5) (thetaHalf 1 * thetaHalf 1) else 0 := by
    by_cases h5 : 5 ∣ n
    · rw [if_pos h5]
      rcases h5 with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left q (by omega)]
      set Mab := q + 3
      rw [coeff_thetaHalf_mul (Or.inl rfl) (Or.inl rfl) q Mab (by omega)]
      refine Finset.sum_of_injOn (fun ab => (2 * ab.1 + ab.2, -ab.1 + 2 * ab.2)) ?_ ?_ ?_ ?_ |>.symm
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro p hp
        simp only [Box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · intro kl hkl hnot
        simp only [Box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_image, Prod.exists, not_exists, not_and] at hkl hnot
        have hne : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) ≠ 2 * ((5 * q : ℕ) : ℤ) := by
          intro hsq
          have hdiv1 : (2 * kl.1 - kl.2) % 5 = 0 := by omega
          have hdiv2 : (kl.1 + 2 * kl.2) % 5 = 0 := by omega
          set a := (2 * kl.1 - kl.2) / 5
          set b := (kl.1 + 2 * kl.2) / 5
          have hk1 : kl.1 = 2 * a + b := by omega
          have hk2 : kl.2 = -a + 2 * b := by omega
          have hab : a * (5 * a + 1) + b * (5 * b + 1) = 2 * (q : ℤ) := by
            rw [hk1, hk2] at hsq; push_cast at hsq; linarith
          have hbd := bound_thetaHalf_pair (Or.inl rfl) (Or.inl rfl) hab
          apply hnot a b
          · constructor <;> omega
          · ext <;> dsimp <;> omega
        push_cast at hne ⊢
        simp [hne]
      · intro p _
        have heq : (2 * p.1 + p.2) * (5 * (2 * p.1 + p.2) + 3) +
            (-p.1 + 2 * p.2) * (5 * (-p.1 + 2 * p.2) + 1) = 2 * ((5 * q : ℕ) : ℤ) ↔
            p.1 * (5 * p.1 + 1) + p.2 * (5 * p.2 + 1) = 2 * (q : ℤ) := by
          push_cast; constructor <;> intro h <;> linarith
        have hsgn : sgn ((2 * p.1 + p.2) + (-p.1 + 2 * p.2)) = sgn (p.1 + p.2) := by
          simp only [sgn]
          have : ((2 * p.1 + p.2) + (-p.1 + 2 * p.2)) % 2 = 0 ↔ (p.1 + p.2) % 2 = 0 := by omega
          simp [this]
        push_cast at heq ⊢
        simp [heq, hsgn]
    · rw [if_neg h5]
      refine Finset.sum_eq_zero fun kl hkl => ?_
      have hmod : (3 * kl.1 + kl.2) % 5 = 0 := (Finset.mem_filter.mp hkl).2
      have hne : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) ≠ 2 * (n : ℤ) := by
        intro hsq
        have hmod2 : (kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1)) % 5 = 0 := by
          have : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) =
              5 * (kl.1 ^ 2 + kl.2 ^ 2) + (3 * kl.1 + kl.2) := by ring
          omega
        omega
      simp [hne]
  have hcoset2 :
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 2),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) =
      -(if 1 ≤ n ∧ 5 ∣ (n - 1) then coeff ((n - 1) / 5) (thetaHalf 3 * thetaHalf 1) else 0) := by
    by_cases h1 : 1 ≤ n ∧ 5 ∣ (n - 1)
    · rw [if_pos h1]
      set q := (n - 1) / 5
      have hnq : n = 5 * q + 1 := by omega
      set Mab := q + 3
      rw [coeff_thetaHalf_mul (Or.inr rfl) (Or.inl rfl) q Mab (by omega), ← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_of_injOn (fun ab => (-2 * ab.1 - ab.2 - 1, ab.1 - 2 * ab.2)) ?_ ?_ ?_ ?_
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro p hp
        simp only [Box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · intro kl hkl hnot
        simp only [Box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_image, Prod.exists, not_exists, not_and] at hkl hnot
        have hne : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) ≠ 2 * (n : ℤ) := by
          intro hsq
          have hdiv1 : (-2 * (kl.1 + 1) + kl.2) % 5 = 0 := by omega
          have hdiv2 : (-(kl.1 + 1) - 2 * kl.2) % 5 = 0 := by omega
          set a := (-2 * (kl.1 + 1) + kl.2) / 5
          set b := (-(kl.1 + 1) - 2 * kl.2) / 5
          have hk1 : kl.1 = -2 * a - b - 1 := by omega
          have hk2 : kl.2 = a - 2 * b := by omega
          have hab : a * (5 * a + 3) + b * (5 * b + 1) = 2 * (q : ℤ) := by
            rw [hk1, hk2, hnq] at hsq; push_cast at hsq; linarith
          have hbd := bound_thetaHalf_pair (Or.inr rfl) (Or.inl rfl) hab
          apply hnot a b
          · constructor <;> omega
          · ext <;> dsimp <;> omega
        simp [hne]
      · intro p _
        have heq : (-2 * p.1 - p.2 - 1) * (5 * (-2 * p.1 - p.2 - 1) + 3) +
            (p.1 - 2 * p.2) * (5 * (p.1 - 2 * p.2) + 1) = 2 * (n : ℤ) ↔
            p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (q : ℤ) := by
          rw [hnq]; push_cast; constructor <;> intro h <;> linarith
        have hsgn : sgn ((-2 * p.1 - p.2 - 1) + (p.1 - 2 * p.2)) = -sgn (p.1 + p.2) :=
          sgn_neg_of_par (by omega)
        simp only [heq, hsgn]; split_ifs <;> ring
    · rw [if_neg h1, neg_zero]
      refine Finset.sum_eq_zero fun kl hkl => ?_
      have hmod : (3 * kl.1 + kl.2) % 5 = 2 := (Finset.mem_filter.mp hkl).2
      have hne : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) ≠ 2 * (n : ℤ) := by
        intro hsq
        have hmod2 : (kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1)) % 5 = 2 := by
          have : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) =
              5 * (kl.1 ^ 2 + kl.2 ^ 2) + (3 * kl.1 + kl.2) := by ring
          omega
        omega
      simp [hne]
  have hcoset4 :
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 4),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) =
      -(if 2 ≤ n ∧ 5 ∣ (n - 2) then coeff ((n - 2) / 5) (thetaHalf 3 * thetaHalf 3) else 0) := by
    by_cases h2 : 2 ≤ n ∧ 5 ∣ (n - 2)
    · rw [if_pos h2]
      set q := (n - 2) / 5
      have hnq : n = 5 * q + 2 := by omega
      set Mab := q + 3
      rw [coeff_thetaHalf_mul (Or.inr rfl) (Or.inr rfl) q Mab (by omega), ← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_of_injOn (fun ab => (2 * ab.1 - ab.2, -ab.1 - 2 * ab.2 - 1)) ?_ ?_ ?_ ?_
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro p hp
        simp only [Box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · intro kl hkl hnot
        simp only [Box, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_image, Prod.exists, not_exists, not_and] at hkl hnot
        have hne : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) ≠ 2 * (n : ℤ) := by
          intro hsq
          have hdiv1 : (2 * kl.1 - (kl.2 + 1)) % 5 = 0 := by omega
          have hdiv2 : (-kl.1 - 2 * (kl.2 + 1)) % 5 = 0 := by omega
          set a := (2 * kl.1 - (kl.2 + 1)) / 5
          set b := (-kl.1 - 2 * (kl.2 + 1)) / 5
          have hk1 : kl.1 = 2 * a - b := by omega
          have hk2 : kl.2 = -a - 2 * b - 1 := by omega
          have hab : a * (5 * a + 3) + b * (5 * b + 3) = 2 * (q : ℤ) := by
            rw [hk1, hk2, hnq] at hsq; push_cast at hsq; linarith
          have hbd := bound_thetaHalf_pair (Or.inr rfl) (Or.inr rfl) hab
          apply hnot a b
          · constructor <;> omega
          · ext <;> dsimp <;> omega
        simp [hne]
      · intro p _
        have heq : (2 * p.1 - p.2) * (5 * (2 * p.1 - p.2) + 3) +
            (-p.1 - 2 * p.2 - 1) * (5 * (-p.1 - 2 * p.2 - 1) + 1) = 2 * (n : ℤ) ↔
            p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 3) = 2 * (q : ℤ) := by
          rw [hnq]; push_cast; constructor <;> intro h <;> linarith
        have hsgn : sgn ((2 * p.1 - p.2) + (-p.1 - 2 * p.2 - 1)) = -sgn (p.1 + p.2) :=
          sgn_neg_of_par (by omega)
        simp only [heq, hsgn]; split_ifs <;> ring
    · rw [if_neg h2, neg_zero]
      refine Finset.sum_eq_zero fun kl hkl => ?_
      have hmod : (3 * kl.1 + kl.2) % 5 = 4 := (Finset.mem_filter.mp hkl).2
      have hne : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) ≠ 2 * (n : ℤ) := by
        intro hsq
        have hmod2 : (kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1)) % 5 = 4 := by
          have : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) =
              5 * (kl.1 ^ 2 + kl.2 ^ 2) + (3 * kl.1 + kl.2) := by ring
          omega
        omega
      simp [hne]
  have hcoset1 :
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 1),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) = 0 := by
    set Mab := n + 3
    set BoxAB := Finset.Icc (-(Mab : ℤ) - 1) Mab ×ˢ Finset.Icc (-(Mab : ℤ) - 1) Mab
    have hbij : (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 1),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) =
        ∑ p ∈ BoxAB,
          if 25 * p.1 ^ 2 + 45 * p.1 + 25 * p.2 ^ 2 + 25 * p.2 + 26 = 2 * (n : ℤ)
          then sgn (p.1 + p.2) else 0 := by
      symm
      refine Finset.sum_of_injOn (fun ab => (2 * ab.1 + ab.2 + 2, -ab.1 + 2 * ab.2)) ?_ ?_ ?_ ?_
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro p hp
        simp only [Box, BoxAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        refine ⟨⟨by omega, by omega⟩, by omega⟩
      · intro kl hkl hnot
        simp only [Box, BoxAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_image, Prod.exists, not_exists, not_and] at hkl hnot
        have hne : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) ≠ 2 * (n : ℤ) := by
          intro hsq
          have hb := hbound_kl kl.1 kl.2 hsq
          have hdiv1 : (2 * (kl.1 - 2) - kl.2) % 5 = 0 := by omega
          have hdiv2 : ((kl.1 - 2) + 2 * kl.2) % 5 = 0 := by omega
          apply hnot ((2 * (kl.1 - 2) - kl.2) / 5) (((kl.1 - 2) + 2 * kl.2) / 5)
          · constructor <;> omega
          · ext <;> dsimp <;> omega
        simp [hne]
      · intro p _
        have heq : (2 * p.1 + p.2 + 2) * (5 * (2 * p.1 + p.2 + 2) + 3) +
            (-p.1 + 2 * p.2) * (5 * (-p.1 + 2 * p.2) + 1) = 2 * (n : ℤ) ↔
            25 * p.1 ^ 2 + 45 * p.1 + 25 * p.2 ^ 2 + 25 * p.2 + 26 = 2 * (n : ℤ) := by
          constructor <;> intro h <;> linarith
        have hsgn : sgn ((2 * p.1 + p.2 + 2) + (-p.1 + 2 * p.2)) = sgn (p.1 + p.2) := by
          simp only [sgn]
          have : ((2 * p.1 + p.2 + 2) + (-p.1 + 2 * p.2)) % 2 = 0 ↔ (p.1 + p.2) % 2 = 0 := by omega
          simp [this]
        simp [heq, hsgn]
    rw [hbij]
    have hswap : (∑ p ∈ BoxAB,
        if 25 * p.1 ^ 2 + 45 * p.1 + 25 * p.2 ^ 2 + 25 * p.2 + 26 = 2 * (n : ℤ)
        then sgn (p.1 + p.2) else 0) =
        -(∑ p ∈ BoxAB,
          if 25 * p.1 ^ 2 + 45 * p.1 + 25 * p.2 ^ 2 + 25 * p.2 + 26 = 2 * (n : ℤ)
          then sgn (p.1 + p.2) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.1, -p.2 - 1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [BoxAB, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1, by omega, by omega⟩
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro p hp
        simp only [BoxAB, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨(p.1, -p.2 - 1), ⟨hp.1, by omega, by omega⟩, Prod.ext rfl (by omega)⟩
      · intro p _
        have hq : 25 * p.1 ^ 2 + 45 * p.1 + 25 * (-p.2 - 1) ^ 2 + 25 * (-p.2 - 1) + 26 =
            25 * p.1 ^ 2 + 45 * p.1 + 25 * p.2 ^ 2 + 25 * p.2 + 26 := by ring
        have hs : sgn (p.1 + (-p.2 - 1)) = -sgn (p.1 + p.2) := sgn_neg_of_par (by omega)
        dsimp
        rw [hq, hs]
        split_ifs <;> ring
    linarith
  have hcoset3 :
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 3),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) = 0 := by
    set Mab := n + 3
    set BoxAB := Finset.Icc (-(Mab : ℤ) - 1) Mab ×ˢ Finset.Icc (-(Mab : ℤ) - 1) Mab
    have hbij : (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 3),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) =
        ∑ p ∈ BoxAB,
          if 25 * p.1 ^ 2 + 25 * p.1 + 25 * p.2 ^ 2 + 15 * p.2 + 8 = 2 * (n : ℤ)
          then -sgn (p.1 + p.2) else 0 := by
      symm
      refine Finset.sum_of_injOn (fun ab => (2 * ab.1 + ab.2 + 1, -ab.1 + 2 * ab.2)) ?_ ?_ ?_ ?_
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro p hp
        simp only [Box, BoxAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · intro kl hkl hnot
        simp only [Box, BoxAB, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Set.mem_image, Prod.exists, not_exists, not_and] at hkl hnot
        have hne : kl.1 * (5 * kl.1 + 3) + kl.2 * (5 * kl.2 + 1) ≠ 2 * (n : ℤ) := by
          intro hsq
          have hb := hbound_kl kl.1 kl.2 hsq
          have hdiv1 : (2 * (kl.1 - 1) - kl.2) % 5 = 0 := by omega
          have hdiv2 : ((kl.1 - 1) + 2 * kl.2) % 5 = 0 := by omega
          apply hnot ((2 * (kl.1 - 1) - kl.2) / 5) (((kl.1 - 1) + 2 * kl.2) / 5)
          · constructor <;> omega
          · ext <;> dsimp <;> omega
        simp [hne]
      · intro p _
        have heq : (2 * p.1 + p.2 + 1) * (5 * (2 * p.1 + p.2 + 1) + 3) +
            (-p.1 + 2 * p.2) * (5 * (-p.1 + 2 * p.2) + 1) = 2 * (n : ℤ) ↔
            25 * p.1 ^ 2 + 25 * p.1 + 25 * p.2 ^ 2 + 15 * p.2 + 8 = 2 * (n : ℤ) := by
          constructor <;> intro h <;> linarith
        have hsgn : sgn ((2 * p.1 + p.2 + 1) + (-p.1 + 2 * p.2)) = -sgn (p.1 + p.2) :=
          sgn_neg_of_par (by omega)
        simp only [heq, hsgn]
    rw [hbij]
    have hswap : (∑ p ∈ BoxAB,
        if 25 * p.1 ^ 2 + 25 * p.1 + 25 * p.2 ^ 2 + 15 * p.2 + 8 = 2 * (n : ℤ)
        then -sgn (p.1 + p.2) else 0) =
        -(∑ p ∈ BoxAB,
          if 25 * p.1 ^ 2 + 25 * p.1 + 25 * p.2 ^ 2 + 15 * p.2 + 8 = 2 * (n : ℤ)
          then -sgn (p.1 + p.2) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (-p.1 - 1, p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [BoxAB, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨by omega, by omega⟩, hp.2⟩
      · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq; ext <;> omega
      · intro p hp
        simp only [BoxAB, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨(-p.1 - 1, p.2), ⟨⟨by omega, by omega⟩, hp.2⟩, Prod.ext (by omega) rfl⟩
      · intro p _
        have hq : 25 * (-p.1 - 1) ^ 2 + 25 * (-p.1 - 1) + 25 * p.2 ^ 2 + 15 * p.2 + 8 =
            25 * p.1 ^ 2 + 25 * p.1 + 25 * p.2 ^ 2 + 15 * p.2 + 8 := by ring
        have hs : sgn ((-p.1 - 1) + p.2) = -sgn (p.1 + p.2) := sgn_neg_of_par (by omega)
        dsimp
        rw [hq, hs]
        split_ifs <;> ring
    linarith
  have hsplit5 : (∑ p ∈ Box,
      if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) =
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 0),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) +
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 1),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) +
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 2),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) +
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 3),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) +
      (∑ p ∈ Box.filter (fun p => (3 * p.1 + p.2) % 5 = 4),
        if p.1 * (5 * p.1 + 3) + p.2 * (5 * p.2 + 1) = 2 * (n : ℤ) then sgn (p.1 + p.2) else 0) := by
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hr5 : (3 * p.1 + p.2) % 5 = 0 ∨ (3 * p.1 + p.2) % 5 = 1 ∨
        (3 * p.1 + p.2) % 5 = 2 ∨ (3 * p.1 + p.2) % 5 = 3 ∨ (3 * p.1 + p.2) % 5 = 4 := by omega
    rcases hr5 with h | h | h | h | h
    · have h1 : (3 * p.1 + p.2) % 5 ≠ 1 := by omega
      have h2 : (3 * p.1 + p.2) % 5 ≠ 2 := by omega
      have h3 : (3 * p.1 + p.2) % 5 ≠ 3 := by omega
      have h4 : (3 * p.1 + p.2) % 5 ≠ 4 := by omega
      rw [if_pos h, if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
    · have h0 : (3 * p.1 + p.2) % 5 ≠ 0 := by omega
      have h2 : (3 * p.1 + p.2) % 5 ≠ 2 := by omega
      have h3 : (3 * p.1 + p.2) % 5 ≠ 3 := by omega
      have h4 : (3 * p.1 + p.2) % 5 ≠ 4 := by omega
      rw [if_neg h0, if_pos h, if_neg h2, if_neg h3, if_neg h4]; ring
    · have h0 : (3 * p.1 + p.2) % 5 ≠ 0 := by omega
      have h1 : (3 * p.1 + p.2) % 5 ≠ 1 := by omega
      have h3 : (3 * p.1 + p.2) % 5 ≠ 3 := by omega
      have h4 : (3 * p.1 + p.2) % 5 ≠ 4 := by omega
      rw [if_neg h0, if_neg h1, if_pos h, if_neg h3, if_neg h4]; ring
    · have h0 : (3 * p.1 + p.2) % 5 ≠ 0 := by omega
      have h1 : (3 * p.1 + p.2) % 5 ≠ 1 := by omega
      have h2 : (3 * p.1 + p.2) % 5 ≠ 2 := by omega
      have h4 : (3 * p.1 + p.2) % 5 ≠ 4 := by omega
      rw [if_neg h0, if_neg h1, if_neg h2, if_pos h, if_neg h4]; ring
    · have h0 : (3 * p.1 + p.2) % 5 ≠ 0 := by omega
      have h1 : (3 * p.1 + p.2) % 5 ≠ 1 := by omega
      have h2 : (3 * p.1 + p.2) % 5 ≠ 2 := by omega
      have h3 : (3 * p.1 + p.2) % 5 ≠ 3 := by omega
      rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h]; ring
  rw [hLHS, hsplit5, hcoset0, hcoset1, hcoset2, hcoset3, hcoset4]
  ring

-- Part 6: Algebraic finale

private lemma f_mul_H5 :
    f * substPow 5 (by omega) H =
      substPow 25 (by omega) f *
        (1 - (X : PowerSeries ℚ) * substPow 5 (by omega) H -
          (X : PowerSeries ℚ) ^ 2 * (substPow 5 (by omega) H) ^ 2) := by
  set H5 := substPow 5 (by omega) H
  set A5 := substPow 5 (by omega) Aser
  set B5 := substPow 5 (by omega) Bser
  set f5 := substPow 5 (by omega) f
  set f25 := substPow 25 (by omega) f
  have hHB : H5 * B5 = A5 := by
    dsimp only [H5, A5, B5]
    rw [← map_mul, H_mul_Bser]
  have hAB5 : A5 * B5 = f5 * f25 := by
    dsimp only [A5, B5, f5, f25]
    rw [← map_mul, Aser_mul_Bser, map_mul, substPow_comp (by omega) (by omega)]
  have hdiss : f * f5 = B5 ^ 2 * (1 - (X : PowerSeries ℚ) * H5 - (X : PowerSeries ℚ) ^ 2 * H5 ^ 2) := by
    rw [← Aser_mul_Bser, Aser_mul_Bser_dissection]
    have h1 : substPow 5 (by omega) (Aser * Bser) = A5 * B5 := map_mul _ _ _
    have hA : substPow 5 (by omega) Aser = A5 := rfl
    have hB : substPow 5 (by omega) Bser = B5 := rfl
    rw [h1, hA, hB, ← hHB]
    ring
  have hmul := congrArg (· * H5) hdiss
  have hLHS : f * f5 * H5 = (f * H5) * f5 := by ring
  have hRHS : B5 ^ 2 * (1 - (X : PowerSeries ℚ) * H5 - (X : PowerSeries ℚ) ^ 2 * H5 ^ 2) * H5 =
      f25 * (1 - (X : PowerSeries ℚ) * H5 - (X : PowerSeries ℚ) ^ 2 * H5 ^ 2) * f5 := by
    calc B5 ^ 2 * (1 - (X : PowerSeries ℚ) * H5 - (X : PowerSeries ℚ) ^ 2 * H5 ^ 2) * H5
        = (H5 * B5 * B5) * (1 - (X : PowerSeries ℚ) * H5 - (X : PowerSeries ℚ) ^ 2 * H5 ^ 2) := by ring
      _ = (A5 * B5) * (1 - (X : PowerSeries ℚ) * H5 - (X : PowerSeries ℚ) ^ 2 * H5 ^ 2) := by rw [hHB]
      _ = (f5 * f25) * (1 - (X : PowerSeries ℚ) * H5 - (X : PowerSeries ℚ) ^ 2 * H5 ^ 2) := by rw [hAB5]
      _ = _ := by ring
  rw [hLHS, hRHS] at hmul
  have hf5_cc : constantCoeff f5 = 1 := by
    dsimp only [f5]; rw [substPow_constantCoeff (by omega), constantCoeff_f]
  have hfin := congrArg (· * f5⁻¹) hmul
  simpa only [mul_assoc, mul_inv_eq_one_of_cc1 hf5_cc, mul_one] using hfin

private lemma coeff_X_pow_mul_substPow5 (m k : ℕ) (G : PowerSeries ℚ) :
    coeff m ((X : PowerSeries ℚ) ^ k * substPow 5 (by omega) G) =
      if k ≤ m ∧ 5 ∣ (m - k) then coeff ((m - k) / 5) G else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases hk : k ≤ m
  · rw [if_pos hk, coeff_substPow (by omega)]
    by_cases h5 : 5 ∣ (m - k) <;> simp [hk, h5]
  · simp [hk]

private lemma main_powerSeries_eq :
    H ^ 2 * H2⁻¹ - H2 * (H ^ 2)⁻¹ = phi ^ 2 * (phi5 ^ 2)⁻¹ - 1 := by
  set f2 := substPow 2 (by omega) f
  set f5 := substPow 5 (by omega) f
  set f10 := substPow 10 (by omega) f
  set f25 := substPow 25 (by omega) f
  set f50 := substPow 50 (by omega) f
  set H5 := substPow 5 (by omega) H
  set H10 := substPow 10 (by omega) H
  set X5 := substPow 5 (by omega) Xtheta
  set Y5 := substPow 5 (by omega) Ytheta
  set phi25 := substPow 25 (by omega) phi
  have hf2_H10 : f2 * H10 =
      f50 * (1 - (X : PowerSeries ℚ) ^ 2 * H10 - (X : PowerSeries ℚ) ^ 4 * H10 ^ 2) := by
    have h := congrArg (substPow 2 (by omega)) f_mul_H5
    dsimp only [f2, f50, H10]
    simp only [map_mul, map_sub, map_one, map_pow, substPow_X (k := 2) (by omega),
      substPow_comp_auto] at h
    simpa only [show 2 * 5 = 10 from rfl, show 2 * 25 = 50 from rfl, ← pow_mul,
      show 2 * 2 = 4 from rfl] using h
  have hphi25_f50 : phi25 * f50 = f25 ^ 2 := by
    have h := congrArg (substPow 25 (by omega)) phi_mul_f2_eq_f_sq
    dsimp only [phi25, f50, f25]
    simp only [map_mul, map_pow, substPow_comp_auto] at h
    simpa only [show 25 * 2 = 50 from rfl] using h
  have hphi5_f10 : phi5 * f10 = f5 ^ 2 := by
    have h := congrArg (substPow 5 (by omega)) phi_mul_f2_eq_f_sq
    dsimp only [f10, f5]
    simp only [map_mul, map_pow, substPow_comp_auto] at h
    rw [← phi5_eq_substPow] at h
    simpa only [show 5 * 2 = 10 from rfl] using h
  have hbase := congrArg (· * (H5 ^ 2 * H10)) phi_mul_f2_eq_f_sq
  have hL_eq : phi * f2 * (H5 ^ 2 * H10) =
      (phi * (f2 * H10)) * H5 ^ 2 := by ring
  have hR_eq : f ^ 2 * (H5 ^ 2 * H10) = (f * H5) ^ 2 * H10 := by ring
  rw [hL_eq, hR_eq, phi_five_dissection, hf2_H10, f_mul_H5] at hbase
  have hphi5_25 : substPow 5 (by omega) phi5 = phi25 := by
    rw [phi5_eq_substPow, substPow_comp (by omega) (by omega)]
  rw [hphi5_25] at hbase
  have hLHS_exp : (phi25 - 2 • ((X : PowerSeries ℚ) * X5) + 2 • ((X : PowerSeries ℚ) ^ 4 * Y5)) *
      (f50 * (1 - (X : PowerSeries ℚ) ^ 2 * H10 - (X : PowerSeries ℚ) ^ 4 * H10 ^ 2)) * H5 ^ 2 =
      substPow 5 (by omega) (f5 ^ 2 * H ^ 2) -
      (X : PowerSeries ℚ) ^ 2 * substPow 5 (by omega) (f5 ^ 2 * H ^ 2 * H2) -
      (X : PowerSeries ℚ) ^ 4 * substPow 5 (by omega) (f5 ^ 2 * H ^ 2 * H2 ^ 2) -
      2 • ((X : PowerSeries ℚ) * substPow 5 (by omega) (Xtheta * f10 * H ^ 2)) +
      2 • ((X : PowerSeries ℚ) ^ 3 * substPow 5 (by omega) (Xtheta * f10 * H ^ 2 * H2)) +
      2 • ((X : PowerSeries ℚ) ^ 5 * substPow 5 (by omega) (Xtheta * f10 * H ^ 2 * H2 ^ 2)) +
      2 • ((X : PowerSeries ℚ) ^ 4 * substPow 5 (by omega) (Ytheta * f10 * H ^ 2)) -
      2 • ((X : PowerSeries ℚ) ^ 6 * substPow 5 (by omega) (Ytheta * f10 * H ^ 2 * H2)) -
      2 • ((X : PowerSeries ℚ) ^ 8 * substPow 5 (by omega) (Ytheta * f10 * H ^ 2 * H2 ^ 2)) := by
    have hs_H2 : substPow 5 (by omega) H2 = H10 := by
      rw [H2_eq_substPow, substPow_comp (by omega) (by omega)]
    have hs_f10 : substPow 5 (by omega) f10 = f50 := by
      dsimp only [f10, f50]
      rw [substPow_comp (by omega) (by omega)]
    have hs_f5 : substPow 5 (by omega) f5 = f25 := by
      dsimp only [f5, f25]
      rw [substPow_comp (by omega) (by omega)]
    have hs_H : substPow 5 (by omega) H = H5 := rfl
    have hs_X : substPow 5 (by omega) Xtheta = X5 := rfl
    have hs_Y : substPow 5 (by omega) Ytheta = Y5 := rfl
    simp only [map_mul, map_pow, hs_f10, hs_H2, hs_f5, hs_H, hs_X, hs_Y,
      nsmul_eq_mul, Nat.cast_ofNat]
    linear_combination (H5 ^ 2 * (1 - (X : PowerSeries ℚ) ^ 2 * H10 - (X : PowerSeries ℚ) ^ 4 * H10 ^ 2)) * hphi25_f50
  have hRHS_exp : (f25 * (1 - (X : PowerSeries ℚ) * H5 - (X : PowerSeries ℚ) ^ 2 * H5 ^ 2)) ^ 2 * H10 =
      substPow 5 (by omega) (f5 ^ 2 * H2) -
      2 • ((X : PowerSeries ℚ) * substPow 5 (by omega) (f5 ^ 2 * H * H2)) -
      (X : PowerSeries ℚ) ^ 2 * substPow 5 (by omega) (f5 ^ 2 * H ^ 2 * H2) +
      2 • ((X : PowerSeries ℚ) ^ 3 * substPow 5 (by omega) (f5 ^ 2 * H ^ 3 * H2)) +
      (X : PowerSeries ℚ) ^ 4 * substPow 5 (by omega) (f5 ^ 2 * H ^ 4 * H2) := by
    have hs_H2 : substPow 5 (by omega) H2 = H10 := by
      rw [H2_eq_substPow, substPow_comp (by omega) (by omega)]
    have hs_f5 : substPow 5 (by omega) f5 = f25 := by
      dsimp only [f5, f25]
      rw [substPow_comp (by omega) (by omega)]
    have hs_H : substPow 5 (by omega) H = H5 := rfl
    simp only [map_mul, map_pow, hs_H2, hs_f5, hs_H]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hLHS_exp, hRHS_exp] at hbase
  have heq_mod0 : f5 ^ 2 * H ^ 2 + 2 * (X : PowerSeries ℚ) * Xtheta * f10 * H ^ 2 * H2 ^ 2 =
      f5 ^ 2 * H2 := by
    ext n
    have h0 := congrArg (coeff (5 * n)) hbase
    have h5x : (if 5 ≤ 5 * n ∧ 5 ∣ (5 * n - 5) then
          coeff ((5 * n - 5) / 5) (Xtheta * f10 * H ^ 2 * H2 ^ 2) else 0) =
        coeff n ((X : PowerSeries ℚ) * Xtheta * f10 * H ^ 2 * H2 ^ 2) := by
      by_cases hn0 : n = 0
      · subst hn0; simp [PowerSeries.coeff_zero_X_mul, mul_assoc]
      · have hle : 5 ≤ 5 * n ∧ 5 ∣ (5 * n - 5) := ⟨by omega, ⟨n - 1, by omega⟩⟩
        rw [if_pos hle, show (5 * n - 5) / 5 = n - 1 by omega]
        have hm : n = (n - 1) + 1 := by omega
        conv_rhs => rw [hm, mul_assoc, mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul]
        simp only [mul_assoc]
    simp only [map_add, map_sub, map_nsmul, coeff_X_pow_mul_substPow5,
      show coeff (5 * n) (substPow 5 (by omega) (f5 ^ 2 * H ^ 2)) = coeff n (f5 ^ 2 * H ^ 2) from
        coeff_mul_substPow (by omega) _ _,
      show coeff (5 * n) (substPow 5 (by omega) (f5 ^ 2 * H2)) = coeff n (f5 ^ 2 * H2) from
        coeff_mul_substPow (by omega) _ _] at h0
    have hz1 : coeff (5 * n) ((X : PowerSeries ℚ) *
        substPow 5 (by omega) (Xtheta * f10 * H ^ 2)) = 0 := by
      rw [show (X : PowerSeries ℚ) = (X : PowerSeries ℚ) ^ 1 from (pow_one _).symm,
        coeff_X_pow_mul_substPow5]
      rw [if_neg (by omega)]
    have hz1' : coeff (5 * n) ((X : PowerSeries ℚ) *
        substPow 5 (by omega) (f5 ^ 2 * H * H2)) = 0 := by
      rw [show (X : PowerSeries ℚ) = (X : PowerSeries ℚ) ^ 1 from (pow_one _).symm,
        coeff_X_pow_mul_substPow5]
      rw [if_neg (by omega)]
    rw [hz1, hz1'] at h0
    simp only [show ¬ (2 ≤ 5 * n ∧ 5 ∣ (5 * n - 2)) from by omega,
      show ¬ (4 ≤ 5 * n ∧ 5 ∣ (5 * n - 4)) from by omega,
      show ¬ (3 ≤ 5 * n ∧ 5 ∣ (5 * n - 3)) from by omega,
      show ¬ (6 ≤ 5 * n ∧ 5 ∣ (5 * n - 6)) from by omega,
      show ¬ (8 ≤ 5 * n ∧ 5 ∣ (5 * n - 8)) from by omega,
      ↓reduceIte, nsmul_eq_mul, Nat.cast_ofNat, mul_zero, sub_zero, add_zero] at h0
    rw [h5x] at h0
    have h2x : coeff n (2 * (X : PowerSeries ℚ) * Xtheta * f10 * H ^ 2 * H2 ^ 2) =
        2 * coeff n ((X : PowerSeries ℚ) * Xtheta * f10 * H ^ 2 * H2 ^ 2) := by
      rw [show 2 * (X : PowerSeries ℚ) * Xtheta * f10 * H ^ 2 * H2 ^ 2 =
          (2 : ℕ) • ((X : PowerSeries ℚ) * Xtheta * f10 * H ^ 2 * H2 ^ 2) by
        rw [nsmul_eq_mul, Nat.cast_ofNat]; ring]
      rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [map_add, h2x]
    exact h0
  have heq_mod4 : 2 * Ytheta * f10 * H ^ 2 = (H ^ 2 + H2) * H ^ 2 * H2 * f5 ^ 2 := by
    ext n
    have h4 := congrArg (coeff (5 * n + 4)) hbase
    have h4a : coeff (5 * n + 4) ((X : PowerSeries ℚ) ^ 4 *
        substPow 5 (by omega) (f5 ^ 2 * H ^ 2 * H2 ^ 2)) =
        coeff n (f5 ^ 2 * H ^ 2 * H2 ^ 2) := by
      rw [coeff_X_pow_mul_substPow5, if_pos ⟨by omega, by omega⟩,
        show (5 * n + 4 - 4) / 5 = n by omega]
    have h4b : coeff (5 * n + 4) ((X : PowerSeries ℚ) ^ 4 *
        substPow 5 (by omega) (Ytheta * f10 * H ^ 2)) =
        coeff n (Ytheta * f10 * H ^ 2) := by
      rw [coeff_X_pow_mul_substPow5, if_pos ⟨by omega, by omega⟩,
        show (5 * n + 4 - 4) / 5 = n by omega]
    have h4c : coeff (5 * n + 4) ((X : PowerSeries ℚ) ^ 4 *
        substPow 5 (by omega) (f5 ^ 2 * H ^ 4 * H2)) =
        coeff n (f5 ^ 2 * H ^ 4 * H2) := by
      rw [coeff_X_pow_mul_substPow5, if_pos ⟨by omega, by omega⟩,
        show (5 * n + 4 - 4) / 5 = n by omega]
    have hz0a : coeff (5 * n + 4) (substPow 5 (by omega) (f5 ^ 2 * H ^ 2)) = 0 := by
      rw [coeff_substPow (by omega), if_neg (by omega)]
    have hz0b : coeff (5 * n + 4) (substPow 5 (by omega) (f5 ^ 2 * H2)) = 0 := by
      rw [coeff_substPow (by omega), if_neg (by omega)]
    have hz1a : coeff (5 * n + 4) ((X : PowerSeries ℚ) *
        substPow 5 (by omega) (Xtheta * f10 * H ^ 2)) = 0 := by
      rw [show (X : PowerSeries ℚ) = (X : PowerSeries ℚ) ^ 1 from (pow_one _).symm,
        coeff_X_pow_mul_substPow5, if_neg (by omega)]
    have hz1b : coeff (5 * n + 4) ((X : PowerSeries ℚ) *
        substPow 5 (by omega) (f5 ^ 2 * H * H2)) = 0 := by
      rw [show (X : PowerSeries ℚ) = (X : PowerSeries ℚ) ^ 1 from (pow_one _).symm,
        coeff_X_pow_mul_substPow5, if_neg (by omega)]
    simp only [map_add, map_sub, map_nsmul, hz0a, hz0b, hz1a, hz1b, h4a, h4b, h4c] at h4
    simp only [coeff_X_pow_mul_substPow5,
      show ¬ (2 ≤ 5 * n + 4 ∧ 5 ∣ (5 * n + 4 - 2)) from by omega,
      show ¬ (3 ≤ 5 * n + 4 ∧ 5 ∣ (5 * n + 4 - 3)) from by omega,
      show ¬ (5 ≤ 5 * n + 4 ∧ 5 ∣ (5 * n + 4 - 5)) from by omega,
      show ¬ (6 ≤ 5 * n + 4 ∧ 5 ∣ (5 * n + 4 - 6)) from by omega,
      show ¬ (8 ≤ 5 * n + 4 ∧ 5 ∣ (5 * n + 4 - 8)) from by omega,
      ↓reduceIte, sub_zero, zero_sub] at h4
    simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_zero, sub_zero, add_zero, zero_add, neg_zero] at h4
    have hring : (H ^ 2 + H2) * H ^ 2 * H2 * f5 ^ 2 =
        f5 ^ 2 * H ^ 4 * H2 + f5 ^ 2 * H ^ 2 * H2 ^ 2 := by ring
    have h2_eq : coeff n (2 * Ytheta * f10 * H ^ 2) = 2 * coeff n (Ytheta * f10 * H ^ 2) := by
      rw [show 2 * Ytheta * f10 * H ^ 2 = (2 : ℕ) • (Ytheta * f10 * H ^ 2) by
        rw [nsmul_eq_mul, Nat.cast_ofNat]; ring]
      rw [map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [hring, map_add, h2_eq]
    linarith
  have hmod0' : 2 * (X : PowerSeries ℚ) * Xtheta * f10 * H ^ 2 * H2 ^ 2 = (H2 - H ^ 2) * f5 ^ 2 := by
    linear_combination heq_mod0
  have hmul_prod : 4 * ((X : PowerSeries ℚ) * Xtheta * Ytheta) * f10 ^ 2 * H ^ 4 * H2 ^ 2 =
      (H2 ^ 2 - H ^ 4) * H ^ 2 * H2 * f5 ^ 4 := by
    calc 4 * ((X : PowerSeries ℚ) * Xtheta * Ytheta) * f10 ^ 2 * H ^ 4 * H2 ^ 2
        = (2 * (X : PowerSeries ℚ) * Xtheta * f10 * H ^ 2 * H2 ^ 2) * (2 * Ytheta * f10 * H ^ 2) := by
            ring
      _ = ((H2 - H ^ 2) * f5 ^ 2) * ((H ^ 2 + H2) * H ^ 2 * H2 * f5 ^ 2) := by
            rw [hmod0', heq_mod4]
      _ = _ := by ring
  have h4XY : 4 * ((X : PowerSeries ℚ) * Xtheta * Ytheta) = phi5 ^ 2 - phi ^ 2 := by
    have h := phi_sq_sub_phi5_sq
    rw [Algebra.smul_def, map_neg, map_ofNat] at h
    linear_combination h
  have hf5_4 : f5 ^ 4 = phi5 ^ 2 * f10 ^ 2 := by
    rw [show f5 ^ 4 = (f5 ^ 2) ^ 2 by ring, ← hphi5_f10]
    ring
  rw [h4XY, hf5_4] at hmul_prod
  have hf10_cc : constantCoeff f10 = 1 := by
    dsimp only [f10]; rw [substPow_constantCoeff (by omega), constantCoeff_f]
  have hH_cc : constantCoeff H = 1 := constantCoeff_H
  have hH2_cc : constantCoeff H2 = 1 := constantCoeff_H2
  have hphi5_cc : constantCoeff phi5 = 1 := constantCoeff_phi5
  have hf10_2_cc : constantCoeff (f10 ^ 2) = 1 := by rw [map_pow, hf10_cc, one_pow]
  have hH2_cc' : constantCoeff (H ^ 2) = 1 := by rw [map_pow, hH_cc, one_pow]
  have hphi5_2_cc : constantCoeff (phi5 ^ 2) = 1 := by rw [map_pow, hphi5_cc, one_pow]
  have hcancel1 := congrArg (· * (f10 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹) hmul_prod
  have hL1 : (phi5 ^ 2 - phi ^ 2) * f10 ^ 2 * H ^ 4 * H2 ^ 2 * (f10 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹ =
      (phi5 ^ 2 - phi ^ 2) * (H ^ 2 * H2) := by
    calc (phi5 ^ 2 - phi ^ 2) * f10 ^ 2 * H ^ 4 * H2 ^ 2 * (f10 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹
        = (phi5 ^ 2 - phi ^ 2) * (H ^ 2 * H2) * (f10 ^ 2 * (f10 ^ 2)⁻¹) *
            (H ^ 2 * (H ^ 2)⁻¹) * (H2 * H2⁻¹) := by ring
      _ = (phi5 ^ 2 - phi ^ 2) * (H ^ 2 * H2) := by
            rw [mul_inv_eq_one_of_cc1 hf10_2_cc, mul_inv_eq_one_of_cc1 hH2_cc',
              mul_inv_eq_one_of_cc1 hH2_cc, mul_one, mul_one, mul_one]
  have hR1 : (H2 ^ 2 - H ^ 4) * H ^ 2 * H2 * (phi5 ^ 2 * f10 ^ 2) *
      (f10 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹ = (H2 ^ 2 - H ^ 4) * phi5 ^ 2 := by
    calc (H2 ^ 2 - H ^ 4) * H ^ 2 * H2 * (phi5 ^ 2 * f10 ^ 2) *
          (f10 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹
        = (H2 ^ 2 - H ^ 4) * phi5 ^ 2 * (f10 ^ 2 * (f10 ^ 2)⁻¹) *
            (H ^ 2 * (H ^ 2)⁻¹) * (H2 * H2⁻¹) := by ring
      _ = (H2 ^ 2 - H ^ 4) * phi5 ^ 2 := by
            rw [mul_inv_eq_one_of_cc1 hf10_2_cc, mul_inv_eq_one_of_cc1 hH2_cc',
              mul_inv_eq_one_of_cc1 hH2_cc, mul_one, mul_one, mul_one]
  rw [hL1, hR1] at hcancel1
  have hcancel2 := congrArg (· * (phi5 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹) hcancel1
  have hL2 : (phi5 ^ 2 - phi ^ 2) * (H ^ 2 * H2) * (phi5 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹ =
      1 - phi ^ 2 * (phi5 ^ 2)⁻¹ := by
    calc (phi5 ^ 2 - phi ^ 2) * (H ^ 2 * H2) * (phi5 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹
        = (phi5 ^ 2 * (phi5 ^ 2)⁻¹ - phi ^ 2 * (phi5 ^ 2)⁻¹) *
            (H ^ 2 * (H ^ 2)⁻¹) * (H2 * H2⁻¹) := by ring
      _ = 1 - phi ^ 2 * (phi5 ^ 2)⁻¹ := by
            rw [mul_inv_eq_one_of_cc1 hphi5_2_cc, mul_inv_eq_one_of_cc1 hH2_cc',
              mul_inv_eq_one_of_cc1 hH2_cc, mul_one, mul_one]
  have hR2 : (H2 ^ 2 - H ^ 4) * phi5 ^ 2 * (phi5 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹ =
      H2 * (H ^ 2)⁻¹ - H ^ 2 * H2⁻¹ := by
    calc (H2 ^ 2 - H ^ 4) * phi5 ^ 2 * (phi5 ^ 2)⁻¹ * (H ^ 2)⁻¹ * H2⁻¹
        = (H2 * (H ^ 2)⁻¹ * (H2 * H2⁻¹) - H ^ 2 * H2⁻¹ * (H ^ 2 * (H ^ 2)⁻¹)) *
            (phi5 ^ 2 * (phi5 ^ 2)⁻¹) := by ring
      _ = H2 * (H ^ 2)⁻¹ - H ^ 2 * H2⁻¹ := by
            rw [mul_inv_eq_one_of_cc1 hphi5_2_cc, mul_inv_eq_one_of_cc1 hH2_cc',
              mul_inv_eq_one_of_cc1 hH2_cc, mul_one, mul_one, mul_one]
  rw [hL2, hR2] at hcancel2
  linear_combination hcancel2

lemma solution_main : ∀ n : ℕ, 0 < n → a n = b n - c n := by
  intro n hn
  have h := congrArg (coeff n) main_powerSeries_eq
  simp only [map_sub, PowerSeries.coeff_one] at h
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  rw [if_neg hne, sub_zero] at h
  unfold a b c
  linarith

end OMA.P_oeis_a285348

theorem OMA.solution : type_of% @OMA.S_oeis_a285348.main := by
  exact OMA.P_oeis_a285348.solution_main
