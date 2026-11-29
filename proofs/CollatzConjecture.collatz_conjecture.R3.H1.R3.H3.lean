import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3

/-! Harmonic rigidity for shortcut-invariant labels. -/

section

open Classical
open scoped BigOperators

/- A monotone function on the naturals that is homogeneous for 2 and 3 is linear. -/

lemma rig_pow_ne (p q : ℕ) (hq : 0 < q) : (2 : ℕ) ^ q ≠ 3 ^ p := by
  intro h
  have h2 : (2 : ℕ) ∣ 3 ^ p := by
    rw [← h]
    exact dvd_pow_self 2 hq.ne'
  have h3 : (2 : ℕ) ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
  omega

lemma rig_irr : Irrational (Real.log 2 / Real.log 3) := by
  rintro ⟨r, hr⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hr' : (r : ℝ) * Real.log 3 = Real.log 2 := by
    rw [hr]; field_simp
  have hrpos : (0 : ℝ) < r := by
    rw [hr]; positivity
  have hrpos' : 0 < r := by exact_mod_cast hrpos
  have hnum : 0 < r.num := Rat.num_pos.mpr hrpos'
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hnat : ((r.num.toNat : ℤ) : ℝ) = (r.num : ℝ) := by
    rw [Int.toNat_of_nonneg hnum.le]
  have hcast : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
    have h1 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    rw [h1, ← hnat, Int.cast_natCast]
  have key : (r.den : ℝ) * Real.log 2 = (r.num.toNat : ℝ) * Real.log 3 := by
    rw [← hr', hcast]; field_simp
  have key2 : Real.log ((2:ℝ) ^ r.den) = Real.log ((3:ℝ) ^ r.num.toNat) := by
    rw [Real.log_pow, Real.log_pow]; exact key
  have key3 : (2:ℝ) ^ r.den = (3:ℝ) ^ r.num.toNat :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity)) key2
  have key4 : (2:ℕ) ^ r.den = 3 ^ r.num.toNat := by exact_mod_cast key3
  exact rig_pow_ne _ _ r.den_pos key4

lemma rig_between (x y : ℝ) (h : x < y) :
    ∃ a b : ℤ, x < a * Real.log 2 + b * Real.log 3 ∧
      a * Real.log 2 + b * Real.log 3 < y := by
  have hd : Dense (AddSubgroup.closure {Real.log 2, Real.log 3} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr rig_irr
  obtain ⟨z, hz, hxz, hzy⟩ := hd.exists_between h
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hz
  obtain ⟨a, b, rfl⟩ := hz
  refine ⟨a, b, ?_, ?_⟩
  · simpa [zsmul_eq_mul] using hxz
  · simpa [zsmul_eq_mul] using hzy

lemma rig_int_split (a : ℤ) : (a : ℝ) = (a.toNat : ℝ) - ((-a).toNat : ℝ) := by
  have h := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg a)
  push_cast at h
  linarith

lemma rig_between_nat (x y : ℝ) (h : x < y) :
    ∃ i j p q : ℕ,
      x + p * Real.log 2 + q * Real.log 3 < i * Real.log 2 + j * Real.log 3 ∧
      i * Real.log 2 + j * Real.log 3 < y + p * Real.log 2 + q * Real.log 3 := by
  obtain ⟨a, b, h1, h2⟩ := rig_between x y h
  refine ⟨a.toNat, b.toNat, (-a).toNat, (-b).toNat, ?_, ?_⟩
  · rw [rig_int_split a, rig_int_split b] at h1
    linarith
  · rw [rig_int_split a, rig_int_split b] at h2
    linarith

lemma rig_log_prod (x : ℝ) (hx : 0 < x) (p q : ℕ) :
    Real.log (x * ((2:ℝ) ^ p * (3:ℝ) ^ q)) = Real.log x + p * Real.log 2 + q * Real.log 3 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  ring

lemma rig_log_prod' (i j : ℕ) :
    Real.log ((2:ℝ) ^ i * (3:ℝ) ^ j) = i * Real.log 2 + j * Real.log 3 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]

lemma rig_exp_between (x y : ℝ) (hx : 0 < x) (hxy : x < y) :
    ∃ i j p q : ℕ, x * ((2:ℝ) ^ p * (3:ℝ) ^ q) < (2:ℝ) ^ i * (3:ℝ) ^ j ∧
      (2:ℝ) ^ i * (3:ℝ) ^ j < y * ((2:ℝ) ^ p * (3:ℝ) ^ q) := by
  have hy : 0 < y := hx.trans hxy
  have hlog : Real.log x < Real.log y := Real.log_lt_log hx hxy
  obtain ⟨i, j, p, q, h1, h2⟩ := rig_between_nat _ _ hlog
  refine ⟨i, j, p, q, ?_, ?_⟩
  · rw [← rig_log_prod x hx, ← rig_log_prod'] at h1
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h1
  · rw [← rig_log_prod y hy, ← rig_log_prod'] at h2
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp h2

lemma rig_scale (Ψ : ℕ → ℝ) (h2 : ∀ n, Ψ (2 * n) = 2 * Ψ n)
    (h3 : ∀ n, Ψ (3 * n) = 3 * Ψ n) (i j n : ℕ) :
    Ψ (2 ^ i * 3 ^ j * n) = (2:ℝ) ^ i * (3:ℝ) ^ j * Ψ n := by
  induction i with
  | zero =>
    induction j with
    | zero => simp
    | succ j ih =>
      have e : 2 ^ 0 * 3 ^ (j + 1) * n = 3 * (2 ^ 0 * 3 ^ j * n) := by ring
      rw [e, h3, ih]; ring
  | succ i ih =>
    have e : 2 ^ (i + 1) * 3 ^ j * n = 2 * (2 ^ i * 3 ^ j * n) := by ring
    rw [e, h2, ih]; ring

lemma rig_squeeze (a b : ℝ) (hb : 0 ≤ b) (h : ∀ ε : ℝ, 0 < ε → a ≤ (1 + ε) * b) : a ≤ b := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hpos : 0 < b + 1 := by linarith
  have h1 := h (δ / (b + 1)) (by positivity)
  have hle : δ / (b + 1) * b ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  linarith

lemma rig_mono_two_three_linear (Ψ : ℕ → ℝ) (hmono : Monotone Ψ)
    (h2 : ∀ n, Ψ (2 * n) = 2 * Ψ n) (h3 : ∀ n, Ψ (3 * n) = 3 * Ψ n) :
    ∀ n, Ψ n = n * Ψ 1 := by
  have h0 : Ψ 0 = 0 := by
    have := h2 0
    simp at this
    linarith
  have hnn : ∀ n, 0 ≤ Ψ n := fun n => h0 ▸ hmono (Nat.zero_le n)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [h0]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hup : ∀ ε : ℝ, 0 < ε → Ψ n ≤ (1 + ε) * (n * Ψ 1) := by
    intro ε hε
    obtain ⟨i, j, p, q, h1, h2'⟩ :=
      rig_exp_between (n:ℝ) ((1 + ε) * n) hn' (by nlinarith)
    have hnat : 2 ^ p * 3 ^ q * n ≤ 2 ^ i * 3 ^ j * 1 := by
      have : ((2 ^ p * 3 ^ q * n : ℕ) : ℝ) ≤ ((2 ^ i * 3 ^ j * 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hΨ := hmono hnat
    rw [rig_scale Ψ h2 h3, rig_scale Ψ h2 h3] at hΨ
    have hc : (0:ℝ) < 2 ^ p * 3 ^ q := by positivity
    have : (2:ℝ) ^ p * 3 ^ q * Ψ n ≤ (2 ^ p * 3 ^ q) * ((1 + ε) * (n * Ψ 1)) := by
      calc (2:ℝ) ^ p * 3 ^ q * Ψ n ≤ 2 ^ i * 3 ^ j * Ψ 1 := hΨ
        _ ≤ ((1 + ε) * n * (2 ^ p * 3 ^ q)) * Ψ 1 :=
            mul_le_mul_of_nonneg_right h2'.le (hnn 1)
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hc
  have hdown : ∀ ε : ℝ, 0 < ε → n * Ψ 1 ≤ (1 + ε) * Ψ n := by
    intro ε hε
    have h1ε : (0:ℝ) < 1 + ε := by linarith
    obtain ⟨i, j, p, q, h1, h2'⟩ :=
      rig_exp_between ((n:ℝ) / (1 + ε)) n (by positivity)
        (by rw [div_lt_iff₀ h1ε]; nlinarith)
    have hnat : 2 ^ i * 3 ^ j * 1 ≤ 2 ^ p * 3 ^ q * n := by
      have : ((2 ^ i * 3 ^ j * 1 : ℕ) : ℝ) ≤ ((2 ^ p * 3 ^ q * n : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have hΨ := hmono hnat
    rw [rig_scale Ψ h2 h3, rig_scale Ψ h2 h3] at hΨ
    have hc : (0:ℝ) < 2 ^ p * 3 ^ q := by positivity
    have h1' : (n:ℝ) * (2 ^ p * 3 ^ q) ≤ (1 + ε) * (2 ^ i * 3 ^ j) := by
      have := h1.le
      rw [div_mul_eq_mul_div, div_le_iff₀ h1ε] at this
      linarith
    have : (2:ℝ) ^ p * 3 ^ q * (n * Ψ 1) ≤ (2 ^ p * 3 ^ q) * ((1 + ε) * Ψ n) := by
      calc (2:ℝ) ^ p * 3 ^ q * (n * Ψ 1) = (n * (2 ^ p * 3 ^ q)) * Ψ 1 := by ring
        _ ≤ ((1 + ε) * (2 ^ i * 3 ^ j)) * Ψ 1 := mul_le_mul_of_nonneg_right h1' (hnn 1)
        _ = (1 + ε) * (2 ^ i * 3 ^ j * Ψ 1) := by ring
        _ ≤ (1 + ε) * (2 ^ p * 3 ^ q * Ψ n) := mul_le_mul_of_nonneg_left hΨ h1ε.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hc
  apply le_antisymm
  · exact rig_squeeze _ _ (mul_nonneg hn'.le (hnn 1)) hup
  · exact rig_squeeze _ _ (hnn n) hdown

namespace H3aux

open Finset Filter Topology

/- Sum lemmas -/

lemma sum_Ico_double (g : ℕ → ℝ) (u v : ℕ) (h : u ≤ v) :
    ∑ n ∈ Finset.Ico (2 * u) (2 * v), g n
      = ∑ n ∈ Finset.Ico u v, (g (2 * n) + g (2 * n + 1)) := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v hv ih =>
    have e1 : 2 * (v + 1) = 2 * v + 1 + 1 := by ring
    rw [e1, Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (by omega),
      Finset.sum_Ico_succ_top hv, ih]
    ring

lemma sum_range_double (g : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Finset.range (2 * X), g n
      = ∑ n ∈ Finset.range X, (g (2 * n) + g (2 * n + 1)) := by
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
  exact sum_Ico_double g 0 X (Nat.zero_le _)

lemma sum_range_triple (g : ℕ → ℝ) (X : ℕ) :
    ∑ n ∈ Finset.range (3 * X), g n
      = ∑ n ∈ Finset.range X, (g (3 * n) + g (3 * n + 1) + g (3 * n + 2)) := by
  induction X with
  | zero => simp
  | succ X ih =>
    have e1 : 3 * (X + 1) = 3 * X + 1 + 1 + 1 := by ring
    rw [e1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

lemma sum_blocks (g : ℕ → ℝ) (L N : ℕ) :
    ∑ n ∈ Finset.range N, ∑ x ∈ Finset.Ico (n * L) ((n + 1) * L), g x
      = ∑ x ∈ Finset.range (N * L), g x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.sum_Ico_consecutive _ (Nat.zero_le _) (Nat.mul_le_mul_right L (Nat.le_succ N))]

/- Indicator functions -/

noncomputable def fb (b : ℕ → Prop) (n : ℕ) : ℝ := if b n then 1 else 0

noncomputable def bd (b : ℕ → Prop) (n : ℕ) : ℝ := if (b n ↔ b (n + 1)) then 0 else 1

noncomputable def mx (b : ℕ → Prop) (n : ℕ) : ℝ :=
  if (b n ↔ b (n + 1)) ∧ ¬ (b n ↔ b (3 * n + 2)) then 1 else 0

noncomputable def ew (b : ℕ → Prop) (n : ℕ) : ℝ := bd b n + mx b n

lemma fb_nonneg (b : ℕ → Prop) (n : ℕ) : 0 ≤ fb b n := by
  unfold fb; split_ifs <;> norm_num

lemma fb_le_one (b : ℕ → Prop) (n : ℕ) : fb b n ≤ 1 := by
  unfold fb; split_ifs <;> norm_num

lemma bd_nonneg (b : ℕ → Prop) (n : ℕ) : 0 ≤ bd b n := by
  unfold bd; split_ifs <;> norm_num

lemma mx_nonneg (b : ℕ → Prop) (n : ℕ) : 0 ≤ mx b n := by
  unfold mx; split_ifs <;> norm_num

lemma ew_nonneg (b : ℕ → Prop) (n : ℕ) : 0 ≤ ew b n :=
  add_nonneg (bd_nonneg b n) (mx_nonneg b n)

lemma bd_le_ew (b : ℕ → Prop) (n : ℕ) : bd b n ≤ ew b n := by
  unfold ew; linarith [mx_nonneg b n]

lemma mx_le_ew (b : ℕ → Prop) (n : ℕ) : mx b n ≤ ew b n := by
  unfold ew; linarith [bd_nonneg b n]

section pointwise

variable (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
  (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2))

include hd ho in
lemma bd_double (n : ℕ) :
    bd b (2 * n) + bd b (2 * n + 1) = bd b n + 2 * mx b n := by
  have h1 : b (2 * n + 1 + 1) ↔ b (n + 1) := by
    have : 2 * n + 1 + 1 = 2 * (n + 1) := by ring
    rw [this]; exact hd (n + 1)
  unfold bd mx
  simp only [hd n, ho n, h1]
  by_cases p : b n <;> by_cases q : b (n + 1) <;> by_cases r : b (3 * n + 2) <;>
    simp [p, q, r] <;> norm_num

include hd ho in
lemma fb_double (n : ℕ) :
    |fb b (2 * n) + fb b (2 * n + 1) - 2 * fb b n| ≤ ew b n := by
  unfold fb ew bd mx
  simp only [hd n, ho n]
  by_cases p : b n <;> by_cases q : b (n + 1) <;> by_cases r : b (3 * n + 2) <;>
    simp [p, q, r] <;> norm_num

lemma fb_three (n : ℕ) :
    |fb b (3 * n + 2) - fb b n| ≤ ew b n := by
  unfold fb ew bd mx
  by_cases p : b n <;> by_cases q : b (n + 1) <;> by_cases r : b (3 * n + 2) <;>
    simp [p, q, r]

lemma fb_succ (n : ℕ) :
    |fb b n - fb b (n + 1)| ≤ bd b n := by
  unfold fb bd
  by_cases p : b n <;> by_cases q : b (n + 1) <;> simp [p, q]

end pointwise

/- Counting lemmas -/

section counting

variable (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
  (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2))

include hd ho in
lemma bd_sum_double (X : ℕ) :
    ∑ n ∈ Finset.range (2 * X), bd b n
      = ∑ n ∈ Finset.range X, bd b n + 2 * ∑ n ∈ Finset.range X, mx b n := by
  rw [sum_range_double, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun n _ => bd_double b hd ho n)

include hd ho in
lemma fb_Ico_double (u v : ℕ) (h : u ≤ v) :
    |∑ n ∈ Finset.Ico (2 * u) (2 * v), fb b n - 2 * ∑ n ∈ Finset.Ico u v, fb b n|
      ≤ ∑ n ∈ Finset.Ico u v, ew b n := by
  rw [sum_Ico_double _ _ _ h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun n _ => fb_double b hd ho n))

lemma fb_sum_triple (X : ℕ) :
    |∑ n ∈ Finset.range (3 * X), fb b n - 3 * ∑ n ∈ Finset.range X, fb b n|
      ≤ 2 * ∑ n ∈ Finset.range (3 * X), bd b n + 3 * ∑ n ∈ Finset.range X, ew b n := by
  rw [sum_range_triple (fb b), sum_range_triple (bd b), Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  have h1 : |fb b (3 * n) - fb b (3 * n + 1)| ≤ bd b (3 * n) := fb_succ b (3 * n)
  have h2 : |fb b (3 * n + 1) - fb b (3 * n + 2)| ≤ bd b (3 * n + 1) := fb_succ b (3 * n + 1)
  have h3 := fb_three b n
  have h4 := bd_nonneg b (3 * n + 2)
  have h5 := bd_nonneg b (3 * n)
  have h6 := bd_nonneg b (3 * n + 1)
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

lemma ew_sum_mono {X Y : ℕ} (h : X ≤ Y) :
    ∑ n ∈ Finset.range X, ew b n ≤ ∑ n ∈ Finset.range Y, ew b n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => ew_nonneg b _)

lemma fb_sum_mono {X Y : ℕ} (h : X ≤ Y) :
    ∑ n ∈ Finset.range X, fb b n ≤ ∑ n ∈ Finset.range Y, fb b n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => fb_nonneg b _)

end counting

/- Summability -/

lemma rec_bound (a h : ℕ → ℝ) (C : ℝ) (ha : ∀ k, 0 ≤ a k)
    (hrec : ∀ k, a (k + 1) ≤ a k / 2 + h k)
    (hC : ∀ K, ∑ k ∈ Finset.range K, h k ≤ C) :
    ∀ K, ∑ k ∈ Finset.range K, a k ≤ 2 * (a 0 + C) := by
  intro K
  have h1 : ∑ k ∈ Finset.range (K + 1), a k = a 0 + ∑ k ∈ Finset.range K, a (k + 1) := by
    rw [Finset.sum_range_succ', add_comm]
  have h2 : ∑ k ∈ Finset.range K, a (k + 1)
      ≤ (∑ k ∈ Finset.range K, a k) / 2 + ∑ k ∈ Finset.range K, h k := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => hrec k)
  have h3 : ∑ k ∈ Finset.range (K + 1), a k = ∑ k ∈ Finset.range K, a k + a K :=
    Finset.sum_range_succ _ _
  have h4 := hC K
  have h5 := ha K
  linarith

lemma rec_summable (a h : ℕ → ℝ) (C : ℝ) (ha : ∀ k, 0 ≤ a k)
    (hrec : ∀ k, a (k + 1) ≤ a k / 2 + h k)
    (hC : ∀ K, ∑ k ∈ Finset.range K, h k ≤ C) : Summable a :=
  summable_of_sum_range_le ha (rec_bound a h C ha hrec hC)

noncomputable def Bk (b : ℕ → Prop) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (2 ^ k), bd b n) / 2 ^ k

noncomputable def Mk (b : ℕ → Prop) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (2 ^ k), mx b n) / 2 ^ k

noncomputable def Ek (b : ℕ → Prop) (k : ℕ) : ℝ :=
  (∑ n ∈ Finset.range (2 ^ k), ew b n) / 2 ^ k

noncomputable def Hn (b : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, mx b n / ((n : ℝ) + 1)

lemma Bk_nonneg (b : ℕ → Prop) (k : ℕ) : 0 ≤ Bk b k :=
  div_nonneg (Finset.sum_nonneg (fun n _ => bd_nonneg b n)) (by positivity)

lemma Mk_nonneg (b : ℕ → Prop) (k : ℕ) : 0 ≤ Mk b k :=
  div_nonneg (Finset.sum_nonneg (fun n _ => mx_nonneg b n)) (by positivity)

lemma Ek_nonneg (b : ℕ → Prop) (k : ℕ) : 0 ≤ Ek b k :=
  div_nonneg (Finset.sum_nonneg (fun n _ => ew_nonneg b n)) (by positivity)

lemma Ek_eq (b : ℕ → Prop) (k : ℕ) : Ek b k = Bk b k + Mk b k := by
  unfold Ek Bk Mk ew
  rw [Finset.sum_add_distrib, add_div]

lemma Hn_nonneg (b : ℕ → Prop) (N : ℕ) : 0 ≤ Hn b N :=
  Finset.sum_nonneg (fun n _ => div_nonneg (mx_nonneg b n) (by positivity))

lemma real_aux1 (A I J P : ℝ) (hP : 0 < P) (h : I ≤ P * 2 * J) :
    (A + I) / (P * 2) ≤ A / P / 2 + J := by
  rw [div_le_iff₀ (by positivity)]
  have h1 : A / P / 2 * (P * 2) = A := by field_simp
  rw [add_mul, h1]
  linarith

lemma Mk_rec (b : ℕ → Prop) (k : ℕ) :
    Mk b (k + 1) ≤ Mk b k / 2 + (Hn b (2 ^ (k + 1)) - Hn b (2 ^ k)) := by
  have hle : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
  have hsplit := Finset.sum_range_add_sum_Ico (mx b) hle
  have hH : Hn b (2 ^ (k + 1)) - Hn b (2 ^ k)
      = ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), mx b n / ((n : ℝ) + 1) := by
    unfold Hn
    rw [Finset.sum_Ico_eq_sub _ hle]
  have hterm : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), mx b n
      ≤ 2 ^ (k + 1) * ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), mx b n / ((n : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun n hn => ?_)
    have hn2 : n + 1 ≤ 2 ^ (k + 1) := (Finset.mem_Ico.mp hn).2
    have hn3 : ((n : ℝ) + 1) ≤ 2 ^ (k + 1) := by exact_mod_cast hn2
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hq : 0 ≤ mx b n / ((n : ℝ) + 1) := div_nonneg (mx_nonneg b n) hpos.le
    calc mx b n = ((n : ℝ) + 1) * (mx b n / ((n : ℝ) + 1)) := by field_simp
      _ ≤ 2 ^ (k + 1) * (mx b n / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_right hn3 hq
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  unfold Mk
  rw [hH, ← hsplit]
  have e : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
  rw [e] at hterm ⊢
  exact real_aux1 _ _ _ _ hp hterm

lemma Mk_summable (b : ℕ → Prop) (C : ℝ) (hC : ∀ N, Hn b N ≤ C) : Summable (Mk b) := by
  refine rec_summable (Mk b) (fun k => Hn b (2 ^ (k + 1)) - Hn b (2 ^ k)) C
    (Mk_nonneg b) (Mk_rec b) (fun K => ?_)
  rw [Finset.sum_range_sub (fun k => Hn b (2 ^ k))]
  have h1 := hC (2 ^ K)
  have h2 := Hn_nonneg b (2 ^ 0)
  linarith

lemma Bk_rec (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
    (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) (k : ℕ) :
    Bk b (k + 1) = Bk b k / 2 + Mk b k := by
  unfold Bk Mk
  rw [pow_succ', bd_sum_double b hd ho]
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  field_simp
  ring

lemma Ek_summable (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
    (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) (C : ℝ) (hC : ∀ N, Hn b N ≤ C) :
    Summable (Ek b) := by
  have hM := Mk_summable b C hC
  have hB : Summable (Bk b) := by
    refine rec_summable (Bk b) (Mk b) (∑' k, Mk b k) (Bk_nonneg b)
      (fun k => (Bk_rec b hd ho k).le) (fun K => ?_)
    exact hM.sum_le_tsum _ (fun i _ => Mk_nonneg b i)
  have : Ek b = fun k => Bk b k + Mk b k := funext (Ek_eq b)
  rw [this]
  exact hB.add hM

/- Dyadic block averages -/

noncomputable def blk (b : ℕ → Prop) (u v m : ℕ) : ℝ :=
  (∑ x ∈ Finset.Ico (u * 2 ^ m) (v * 2 ^ m), fb b x) / 2 ^ m

noncomputable def eblk (b : ℕ → Prop) (u v m : ℕ) : ℝ :=
  (∑ x ∈ Finset.Ico (u * 2 ^ m) (v * 2 ^ m), ew b x) / 2 ^ m

lemma eblk_nonneg (b : ℕ → Prop) (u v m : ℕ) : 0 ≤ eblk b u v m :=
  div_nonneg (Finset.sum_nonneg (fun n _ => ew_nonneg b n)) (by positivity)

lemma blk_zero_eq (b : ℕ → Prop) (n m : ℕ) :
    blk b 0 n m = (∑ x ∈ Finset.range (n * 2 ^ m), fb b x) / 2 ^ m := by
  unfold blk
  rw [Nat.zero_mul, Finset.range_eq_Ico]

lemma eblk_zero_eq (b : ℕ → Prop) (n m : ℕ) :
    eblk b 0 n m = (∑ x ∈ Finset.range (n * 2 ^ m), ew b x) / 2 ^ m := by
  unfold eblk
  rw [Nat.zero_mul, Finset.range_eq_Ico]

lemma real_aux2 (A B E P : ℝ) (hP : 0 < P) (h : |A - 2 * B| ≤ E) :
    |A / (P * 2) - B / P| ≤ E / P / 2 := by
  have h1 : A / (P * 2) - B / P = (A - 2 * B) / (P * 2) := by field_simp
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < P * 2), div_div]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma blk_step (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
    (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) (u v m : ℕ) (h : u ≤ v) :
    |blk b u v (m + 1) - blk b u v m| ≤ eblk b u v m / 2 := by
  have key := fb_Ico_double b hd ho (u * 2 ^ m) (v * 2 ^ m) (Nat.mul_le_mul_right _ h)
  have eu : u * 2 ^ (m + 1) = 2 * (u * 2 ^ m) := by ring
  have ev : v * 2 ^ (m + 1) = 2 * (v * 2 ^ m) := by ring
  have e : (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
  unfold blk eblk
  rw [eu, ev, e]
  exact real_aux2 _ _ _ _ (by positivity) key

lemma real_aux3 (S S' P Q : ℝ) (hP : 0 < P) (hQ : 0 < Q) (h : S ≤ S') :
    S / P ≤ Q * (S' / (P * Q)) := by
  have h1 : Q * (S' / (P * Q)) = S' / P := by field_simp
  rw [h1]
  exact div_le_div_of_nonneg_right h hP.le

lemma eblk_zero_le (b : ℕ → Prop) (n m : ℕ) : eblk b 0 n m ≤ 2 ^ n * Ek b (m + n) := by
  rw [eblk_zero_eq]
  unfold Ek
  have h1 : n * 2 ^ m ≤ 2 ^ (m + n) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
  have e : (2 : ℝ) ^ (m + n) = 2 ^ m * 2 ^ n := pow_add _ _ _
  rw [e]
  exact real_aux3 _ _ _ _ (by positivity) (by positivity) (ew_sum_mono b h1)

lemma eblk_zero_summable (b : ℕ → Prop) (hE : Summable (Ek b)) (n : ℕ) :
    Summable (fun m => eblk b 0 n m) :=
  Summable.of_nonneg_of_le (fun m => eblk_nonneg b 0 n m) (fun m => eblk_zero_le b n m)
    (((summable_nat_add_iff n).mpr hE).mul_left (2 ^ n))

lemma blk_zero_tendsto (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
    (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) (hE : Summable (Ek b)) (n : ℕ) :
    ∃ L, Tendsto (fun m => blk b 0 n m) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  refine cauchySeq_of_dist_le_of_summable (fun m => eblk b 0 n m / 2) (fun m => ?_)
    ((eblk_zero_summable b hE n).div_const 2)
  rw [Real.dist_eq, abs_sub_comm]
  exact blk_step b hd ho 0 n m (Nat.zero_le _)

/- Properties of the limit function -/

lemma Psi_mono (b : ℕ → Prop) (Ψ : ℕ → ℝ)
    (hΨ : ∀ n, Tendsto (fun m => blk b 0 n m) atTop (𝓝 (Ψ n))) : Monotone Ψ := by
  intro n n' h
  refine le_of_tendsto_of_tendsto' (hΨ n) (hΨ n') (fun m => ?_)
  rw [blk_zero_eq, blk_zero_eq]
  exact div_le_div_of_nonneg_right (fb_sum_mono b (Nat.mul_le_mul_right _ h)) (by positivity)

lemma Psi_two (b : ℕ → Prop) (Ψ : ℕ → ℝ)
    (hΨ : ∀ n, Tendsto (fun m => blk b 0 n m) atTop (𝓝 (Ψ n))) (n : ℕ) :
    Ψ (2 * n) = 2 * Ψ n := by
  have h1 : Tendsto (fun m => 2 * blk b 0 n (m + 1)) atTop (𝓝 (2 * Ψ n)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr (hΨ n)).const_mul 2
  have h2 : ∀ m, blk b 0 (2 * n) m = 2 * blk b 0 n (m + 1) := by
    intro m
    rw [blk_zero_eq, blk_zero_eq]
    have e : n * 2 ^ (m + 1) = 2 * n * 2 ^ m := by ring
    have e2 : (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
    rw [e, e2]
    field_simp
  exact tendsto_nhds_unique ((hΨ (2 * n)).congr h2) h1

lemma real_aux4 (A B E1 E2 P : ℝ) (hP : 0 < P) (h : |A - 3 * B| ≤ 2 * E1 + 3 * E2) :
    |A / P - 3 * (B / P)| ≤ 2 * (E1 / P) + 3 * (E2 / P) := by
  have h1 : A / P - 3 * (B / P) = (A - 3 * B) / P := by ring
  have h2 : 2 * (E1 / P) + 3 * (E2 / P) = (2 * E1 + 3 * E2) / P := by ring
  rw [h1, h2, abs_div, abs_of_pos hP]
  exact div_le_div_of_nonneg_right h hP.le

lemma Psi_three (b : ℕ → Prop) (hE : Summable (Ek b)) (Ψ : ℕ → ℝ)
    (hΨ : ∀ n, Tendsto (fun m => blk b 0 n m) atTop (𝓝 (Ψ n))) (n : ℕ) :
    Ψ (3 * n) = 3 * Ψ n := by
  have h1 : Tendsto (fun m => blk b 0 (3 * n) m - 3 * blk b 0 n m) atTop
      (𝓝 (Ψ (3 * n) - 3 * Ψ n)) := (hΨ (3 * n)).sub ((hΨ n).const_mul 3)
  have h0 : Tendsto (fun m => 2 * eblk b 0 (3 * n) m + 3 * eblk b 0 n m) atTop (𝓝 0) := by
    have a1 := ((eblk_zero_summable b hE (3 * n)).tendsto_atTop_zero).const_mul 2
    have a2 := ((eblk_zero_summable b hE n).tendsto_atTop_zero).const_mul 3
    simpa using a1.add a2
  have h2 : Tendsto (fun m => blk b 0 (3 * n) m - 3 * blk b 0 n m) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) h0
    rw [Real.norm_eq_abs, blk_zero_eq, blk_zero_eq, eblk_zero_eq, eblk_zero_eq]
    have key := fb_sum_triple b (n * 2 ^ m)
    have e : 3 * (n * 2 ^ m) = 3 * n * 2 ^ m := by ring
    rw [e] at key
    have hbd : ∑ x ∈ Finset.range (3 * n * 2 ^ m), bd b x
        ≤ ∑ x ∈ Finset.range (3 * n * 2 ^ m), ew b x :=
      Finset.sum_le_sum (fun x _ => bd_le_ew b x)
    exact real_aux4 _ _ _ _ _ (by positivity) (key.trans (by linarith))
  have h3 := tendsto_nhds_unique h1 h2
  linarith

/- Deviation of unit blocks -/

lemma blk_unit (b : ℕ → Prop) (n : ℕ) : blk b n (n + 1) 0 = fb b n := by
  unfold blk
  simp

lemma blk_dev (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
    (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) (n m : ℕ) :
    |blk b n (n + 1) m - fb b n| ≤ ∑ i ∈ Finset.range m, eblk b n (n + 1) i / 2 := by
  induction m with
  | zero => simp [blk_unit]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := blk_step b hd ho n (n + 1) m (Nat.le_succ n)
    have h2 : blk b n (n + 1) (m + 1) - fb b n
        = (blk b n (n + 1) (m + 1) - blk b n (n + 1) m) + (blk b n (n + 1) m - fb b n) := by
      ring
    rw [h2]
    exact (abs_add_le _ _).trans (by linarith)

lemma eblk_sum (b : ℕ → Prop) (k i : ℕ) :
    ∑ n ∈ Finset.range (2 ^ k), eblk b n (n + 1) i = 2 ^ k * Ek b (i + k) := by
  unfold eblk Ek
  rw [← Finset.sum_div, sum_blocks (ew b) (2 ^ i) (2 ^ k)]
  have e : 2 ^ k * 2 ^ i = 2 ^ (i + k) := by ring
  have e2 : (2 : ℝ) ^ (i + k) = 2 ^ i * 2 ^ k := pow_add _ _ _
  rw [e, e2]
  field_simp

noncomputable def Tk (b : ℕ → Prop) (k : ℕ) : ℝ := (∑' i, Ek b (i + k)) / 2

lemma Tk_tendsto (b : ℕ → Prop) : Tendsto (Tk b) atTop (𝓝 0) := by
  have h := (tendsto_sum_nat_add (Ek b)).div_const 2
  rw [zero_div] at h
  exact h

lemma blk_dev_sum (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
    (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) (hE : Summable (Ek b)) (k m : ℕ) :
    ∑ n ∈ Finset.range (2 ^ k), |blk b n (n + 1) m - fb b n| ≤ 2 ^ k * Tk b k := by
  have hs : Summable (fun i => Ek b (i + k)) := (summable_nat_add_iff k).mpr hE
  have hle := hs.sum_le_tsum (Finset.range m) (fun i _ => Ek_nonneg b (i + k))
  calc ∑ n ∈ Finset.range (2 ^ k), |blk b n (n + 1) m - fb b n|
      ≤ ∑ n ∈ Finset.range (2 ^ k), ∑ i ∈ Finset.range m, eblk b n (n + 1) i / 2 :=
        Finset.sum_le_sum (fun n _ => blk_dev b hd ho n m)
    _ = ∑ i ∈ Finset.range m, (2 ^ k * Ek b (i + k)) / 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [← Finset.sum_div, eblk_sum]
    _ = 2 ^ k * ((∑ i ∈ Finset.range m, Ek b (i + k)) / 2) := by
        rw [← Finset.sum_div, ← Finset.mul_sum]
        ring
    _ ≤ 2 ^ k * Tk b k := by
        unfold Tk
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (by norm_num))
          (by positivity)

lemma blk_sub (b : ℕ → Prop) (n m : ℕ) :
    blk b n (n + 1) m = blk b 0 (n + 1) m - blk b 0 n m := by
  rw [blk_zero_eq, blk_zero_eq]
  unfold blk
  rw [Finset.sum_Ico_eq_sub _ (Nat.mul_le_mul_right _ (Nat.le_succ n)), sub_div]

lemma dev_limit (b : ℕ → Prop) (hd : ∀ n, b (2 * n) ↔ b n)
    (ho : ∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) (hE : Summable (Ek b)) (Ψ : ℕ → ℝ)
    (hΨ : ∀ n, Tendsto (fun m => blk b 0 n m) atTop (𝓝 (Ψ n))) (c : ℝ)
    (hc : ∀ n, Ψ (n + 1) - Ψ n = c) (k : ℕ) :
    ∑ n ∈ Finset.range (2 ^ k), |c - fb b n| ≤ 2 ^ k * Tk b k := by
  have hlim : Tendsto (fun m => ∑ n ∈ Finset.range (2 ^ k), |blk b n (n + 1) m - fb b n|)
      atTop (𝓝 (∑ n ∈ Finset.range (2 ^ k), |c - fb b n|)) := by
    refine tendsto_finsetSum _ (fun n _ => ?_)
    have h1 : Tendsto (fun m => blk b n (n + 1) m) atTop (𝓝 c) := by
      have h2 := (hΨ (n + 1)).sub (hΨ n)
      rw [hc n] at h2
      exact h2.congr (fun m => (blk_sub b n m).symm)
    exact (h1.sub_const (fb b n)).abs
  exact le_of_tendsto' hlim (fun m => blk_dev_sum b hd ho hE k m)

/- Conclusion -/

lemma c_zero_or_one (b : ℕ → Prop) (c : ℝ)
    (hT : ∀ k, ∑ n ∈ Finset.range (2 ^ k), |c - fb b n| ≤ 2 ^ k * Tk b k) :
    c = 0 ∨ c = 1 := by
  have hmin : ∀ k, min |c| |c - 1| ≤ Tk b k := by
    intro k
    have h1 : ∑ _n ∈ Finset.range (2 ^ k), min |c| |c - 1|
        ≤ ∑ n ∈ Finset.range (2 ^ k), |c - fb b n| := by
      refine Finset.sum_le_sum (fun n _ => ?_)
      unfold fb
      split_ifs
      · exact min_le_right _ _
      · rw [sub_zero]; exact min_le_left _ _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have h2 := h1.trans (hT k)
    push_cast at h2
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h0 : min |c| |c - 1| ≤ 0 := ge_of_tendsto' (Tk_tendsto b) hmin
  rcases min_le_iff.mp h0 with h | h
  · left
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  · right
    have h3 := abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
    linarith

lemma sparse_of_dyadic (p : ℕ → Prop) [DecidablePred p] (T : ℕ → ℝ)
    (hT : Tendsto T atTop (𝓝 0))
    (h : ∀ k, (((Finset.range (2 ^ k)).filter p).card : ℝ) ≤ 2 ^ k * T k) :
    ∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      d * ((Finset.range X).filter p).card < X := by
  intro d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hev : ∀ᶠ k in atTop, T k < 1 / (2 * d) :=
    (tendsto_order.1 hT).2 (1 / (2 * d)) (by positivity)
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp hev
  refine ⟨2 ^ k0, fun X hX => ?_⟩
  have hX0 : X ≠ 0 := by
    have : 0 < 2 ^ k0 := by positivity
    omega
  have hlo : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 hX0
  have hhi : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  generalize Nat.log 2 X = k at hlo hhi
  have hk : k0 ≤ k + 1 := by
    have : 2 ^ k0 < 2 ^ (k + 1) := lt_of_le_of_lt hX hhi
    exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this).le
  have hTk := hk0 (k + 1) hk
  have hcard : ((Finset.range X).filter p).card ≤ ((Finset.range (2 ^ (k + 1))).filter p).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hhi.le))
  have hc0 : (((Finset.range X).filter p).card : ℝ)
      ≤ (((Finset.range (2 ^ (k + 1))).filter p).card : ℝ) := by exact_mod_cast hcard
  have hc1 := h (k + 1)
  have hc2 : (2 : ℝ) ^ (k + 1) * T (k + 1) < 2 ^ (k + 1) * (1 / (2 * d)) :=
    mul_lt_mul_of_pos_left hTk (by positivity)
  have hc3 : (d : ℝ) * (2 ^ (k + 1) * (1 / (2 * d))) = 2 ^ k := by
    rw [pow_succ]
    field_simp
  have hXr : (2 : ℝ) ^ k ≤ X := by exact_mod_cast hlo
  have hfin : (d : ℝ) * (((Finset.range X).filter p).card : ℝ) < X := by
    calc (d : ℝ) * (((Finset.range X).filter p).card : ℝ)
        ≤ d * (2 ^ (k + 1) * T (k + 1)) :=
          mul_le_mul_of_nonneg_left (hc0.trans hc1) hd'.le
      _ < d * (2 ^ (k + 1) * (1 / (2 * d))) := mul_lt_mul_of_pos_left hc2 hd'
      _ = 2 ^ k := hc3
      _ ≤ X := hXr
  exact_mod_cast hfin

lemma mx_div (b : ℕ → Prop) (n : ℕ) :
    mx b n / ((n : ℝ) + 1)
      = if (b n ↔ b (n + 1)) ∧ ¬ (b n ↔ b (3 * n + 2))
        then (1 : ℝ) / ((n : ℝ) + 1) else 0 := by
  unfold mx
  split_ifs <;> simp

/- Assembly -/

lemma main_aux :
  ∀ b : ℕ → Prop,
    (∀ n, b (2 * n) ↔ b n) →
    (∀ n, b (2 * n + 1) ↔ b (3 * n + 2)) →
    (∃ C : ℝ, ∀ N : ℕ,
      (∑ n ∈ Finset.range N,
        if (b n ↔ b (n + 1)) ∧ ¬ (b n ↔ b (3 * n + 2))
        then (1 : ℝ) / ((n : ℝ) + 1) else 0) ≤ C) →
    (∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      d * ((Finset.range X).filter b).card < X) ∨
    (∀ d : ℕ, 0 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
      d * ((Finset.range X).filter (fun n => ¬ b n)).card < X) := by
  intro b hd ho hC
  obtain ⟨C, hC⟩ := hC
  have hH : ∀ N, Hn b N ≤ C := by
    intro N
    unfold Hn
    rw [Finset.sum_congr rfl (fun n _ => mx_div b n)]
    exact hC N
  have hE : Summable (Ek b) := Ek_summable b hd ho C hH
  choose Ψ hΨ using blk_zero_tendsto b hd ho hE
  have hlin := rig_mono_two_three_linear Ψ (Psi_mono b Ψ hΨ) (Psi_two b Ψ hΨ)
    (Psi_three b hE Ψ hΨ)
  have hc : ∀ n, Ψ (n + 1) - Ψ n = Ψ 1 := by
    intro n
    rw [hlin (n + 1), hlin n]
    push_cast
    ring
  have hdev := dev_limit b hd ho hE Ψ hΨ (Ψ 1) hc
  rcases c_zero_or_one b (Ψ 1) hdev with h0 | h1
  · left
    refine sparse_of_dyadic b (Tk b) (Tk_tendsto b) (fun k => ?_)
    have h2 := hdev k
    rw [h0] at h2
    rw [Finset.natCast_card_filter]
    refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold fb
    split_ifs <;> simp
  · right
    refine sparse_of_dyadic (fun n => ¬ b n) (Tk b) (Tk_tendsto b) (fun k => ?_)
    have h2 := hdev k
    rw [h1] at h2
    rw [Finset.natCast_card_filter]
    refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold fb
    split_ifs <;> simp

end H3aux

end

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3.H3 :=
  H3aux.main_aux
