import OMAStatements.S_oeis_a359264

namespace OMA.A359264Proof

open OMA.S_oeis_a359264 Finset PowerSeries
open scoped BigOperators

private def ok (n : ℕ) : Bool := n != 3 * 2 ^ Nat.log 2 (n / 3)

private theorem ok_iff (n : ℕ) : ok n = true ↔ allowed n := by
  simp [ok, allowed]
  constructor
  · intro h k hk
    apply h
    subst n
    rw [show 3 * 2 ^ k / 3 = 2 ^ k by omega, Nat.log_pow (by decide : 1 < 2)]
  · intro h
    exact h _

private def g (n : ℕ) : ℤ := if ok n then 1 else 0
private def f (n : ℕ) : ℤ := if ok n then 0 else 1
private def U : PowerSeries ℤ := PowerSeries.mk fun _ => 1
private def F : PowerSeries ℤ := PowerSeries.mk f
private def G : PowerSeries ℤ := PowerSeries.mk g

private theorem coeff_product (A B : PowerSeries ℤ) (n : ℕ) :
    coeff n (A * B) = ∑ i ∈ range (n + 1), coeff i A * coeff (n - i) B := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i A * coeff j B) n

private theorem coeff_U (n : ℕ) : coeff n U = 1 := coeff_mk _ _
private theorem coeff_F (n : ℕ) : coeff n F = f n := coeff_mk _ _
private theorem coeff_G (n : ℕ) : coeff n G = g n := coeff_mk _ _

private def count (n : ℕ) : ℤ :=
  ∑ x ∈ range (n + 1), ∑ y ∈ range (n - x + 1), g x * g y * g (n - x - y)

private theorem cube_count (n : ℕ) : coeff n (G ^ 3) = count n := by
  rw [show G ^ 3 = G * (G * G) by ring, coeff_product]
  simp_rw [coeff_product, coeff_G, Finset.mul_sum, ← mul_assoc]
  rfl

private theorem count_eq (n : ℕ) : count n = c n := by
  classical
  let s := (range (n + 1)).sigma fun x => range (n - x + 1)
  have hs (p : Σ _ : ℕ, ℕ) : p ∈ s ↔ p.1 ≤ n ∧ p.2 ≤ n - p.1 := by
    simp [s]
  have hsum : count n = ∑ p ∈ s, if
      allowed p.1 ∧ allowed p.2 ∧ allowed (n - p.1 - p.2) then (1 : ℤ) else 0 := by
    rw [Finset.sum_sigma]
    unfold count
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [g, ok_iff]
    split_ifs <;> simp_all
  rw [hsum, Finset.sum_boole]
  congr 1
  unfold c
  refine Finset.card_bij (fun p _ => (p.1, p.2, n - p.1 - p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, hs] at hp
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, by omega, by omega⟩, by omega, hp.2⟩
  · intro p _ q _ h
    cases p
    cases q
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, _⟩ := h
    rfl
  · rintro ⟨x, y, z⟩ ht
    simp only [mem_filter, mem_product, mem_range] at ht
    refine ⟨⟨x, y⟩, ?_, ?_⟩
    · simp only [mem_filter, hs]
      obtain ⟨_, he, hx, hy, hz⟩ := ht
      exact ⟨⟨by omega, by omega⟩, hx, hy, by rwa [show n - x - y = z by omega]⟩
    · simp only [Prod.mk.injEq, true_and]
      omega

private theorem one_sub_X_coeff (A : PowerSeries ℤ) (n : ℕ) :
    coeff (n + 1) ((1 - X) * A) = coeff (n + 1) A - coeff n A := by
  rw [sub_mul, map_sub, one_mul]
  simpa only [pow_one] using congrArg (coeff (n + 1) A - ·) (coeff_X_pow_mul A 1 n)

private theorem geom : (1 - X) * U = 1 := by
  ext n
  cases n with
  | zero => simp [sub_mul, U, constantCoeff_mk]
  | succ n => simp [one_sub_X_coeff, coeff_U, coeff_one]

private theorem good_series : G = U - F := by
  ext n
  simp only [map_sub, coeff_G, coeff_U, coeff_F, g, f]
  split <;> decide

private def excluded (n : ℕ) : ℤ :=
  ∑ i ∈ range (n + 1), f i

private theorem f_nonneg (n : ℕ) : 0 ≤ f n := by unfold f; split <;> decide
private theorem f_le_one (n : ℕ) : f n ≤ 1 := by unfold f; split <;> decide

private theorem excluded_mono : Monotone excluded := by
  intro i j hij
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun k _ _ => f_nonneg k)

private theorem pair_nonneg (n : ℕ) : 0 ≤ coeff n (F ^ 2) := by
  rw [pow_two, coeff_product]
  exact sum_nonneg fun i _ => mul_nonneg (f_nonneg _) (f_nonneg _)

private theorem pair_bound (n : ℕ) : coeff n (F ^ 2) ≤ excluded n := by
  rw [pow_two, coeff_product]
  simp only [coeff_F]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (f_nonneg _) (f_le_one _)

private theorem triple_nonneg (n : ℕ) : 0 ≤ coeff n (F ^ 3) := by
  rw [show F ^ 3 = F * F ^ 2 by ring, coeff_product]
  exact sum_nonneg fun i _ => mul_nonneg (f_nonneg _) (pair_nonneg _)

private theorem triple_bound (n : ℕ) : coeff n (F ^ 3) ≤ excluded n ^ 2 := by
  rw [show F ^ 3 = F * F ^ 2 by ring, coeff_product]
  simp only [coeff_F]
  calc
    _ ≤ ∑ i ∈ range (n + 1), f i * excluded n :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((pair_bound _).trans (excluded_mono (Nat.sub_le _ _))) (f_nonneg _)
    _ = _ := by rw [← sum_mul, ← excluded, pow_two]

-- Multiplication by `1 - X` takes first differences of coefficients.
-- After expanding the cube, the remaining cubic term is bounded by the
-- square of the number of excluded parts up to the coefficient index.
private theorem difference_bound (n : ℕ) :
    (n : ℤ) + 2 - 3 * excluded (n + 1) - excluded (n + 1) ^ 2 ≤ a n := by
  have h : (1 - X) * G ^ 3 = U ^ 2 - 3 * (U * F) + 3 * F ^ 2 - (1 - X) * F ^ 3 := by
    rw [good_series]
    calc
      _ = ((1 - X) * U) * (U ^ 2 - 3 * (U * F) + 3 * F ^ 2) - (1 - X) * F ^ 3 := by ring
      _ = _ := by rw [geom, one_mul]
  have hc := congrArg (coeff (n + 1)) h
  have hs (A : PowerSeries ℤ) : coeff (n + 1) (3 * A) = 3 * coeff (n + 1) A := by
    change coeff (n + 1) ((↑(3 : ℕ) : PowerSeries ℤ) * A) =
      (↑(3 : ℕ) : ℤ) * coeff (n + 1) A
    simp only [← nsmul_eq_mul, map_nsmul]
  have hu (m : ℕ) : coeff m (U ^ 2) = (m : ℤ) + 1 := by
    rw [pow_two, coeff_product]
    simp [coeff_U]
  have hf (m : ℕ) : coeff m (U * F) = excluded m := by
    rw [mul_comm, coeff_product]
    simp [coeff_U, coeff_F, excluded]
  simp only [one_sub_X_coeff, cube_count, count_eq, map_sub, map_add, hs, hu, hf,
    Nat.cast_add, Nat.cast_one] at hc
  have hp := pair_nonneg (n + 1)
  have ht := triple_bound (n + 1)
  have ht' := triple_nonneg n
  unfold a
  linarith

private theorem excluded_bound (n : ℕ) :
    excluded n ≤ (Nat.log 2 (n / 3) : ℤ) + 1 := by
  classical
  let k := Nat.log 2 (n / 3)
  let e : ℕ ↪ ℕ := ⟨fun j => 3 * 2 ^ j, by
    intro x y h
    change 3 * 2 ^ x = 3 * 2 ^ y at h
    have h' : 2 ^ x = 2 ^ y := by omega
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h'.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h'.ge)⟩
  have hsub : (range (n + 1)).filter (fun i => ¬ allowed i) ⊆ (range (k + 1)).map e := by
    intro i hi
    obtain ⟨hi, hbad⟩ := mem_filter.mp hi
    obtain ⟨j, rfl⟩ : ∃ j, i = 3 * 2 ^ j := by simpa [allowed] using hbad
    have hj : 2 ^ j ≤ n / 3 := by
      have := mem_range.mp hi
      omega
    have hjk : j < k + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (hj.trans_lt (Nat.lt_pow_succ_log_self (by decide) (n / 3)))
    exact mem_map.mpr ⟨j, mem_range.mpr hjk, rfl⟩
  have hb := card_le_card hsub
  rw [card_map, card_range] at hb
  have hsum : excluded n = ((range (n + 1)).filter (fun i => ¬ allowed i)).card := by
    unfold excluded
    rw [← Finset.sum_boole]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : ok i = true
    · simp [f, h, (ok_iff i).mp h]
    · have hn : ¬ allowed i := fun ha => h ((ok_iff i).mpr ha)
      simp [f, h, hn]
  rw [hsum]
  exact_mod_cast hb

private theorem exponential_bound (k : ℕ) (hk : 4 ≤ k) :
    3 * ((k : ℤ) + 1) + ((k : ℤ) + 1) ^ 2 < 3 * 2 ^ k + 1 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show (4 + (t + 1) : ℕ) = (4 + t) + 1 by omega]
    have hpow : (2 : ℤ) ^ (4 + t + 1) = 2 ^ (4 + t) * 2 := pow_succ _ _
    rw [hpow]
    push_cast at ih ⊢
    have ht : (0 : ℤ) ≤ t := Int.natCast_nonneg t
    have hi : 3 * (4 + (t : ℤ) + 1) + (4 + (t : ℤ) + 1) ^ 2 ≤
        3 * 2 ^ (4 + t) := by omega
    nlinarith

private theorem large (n : ℕ) (hn : 48 ≤ n + 1) : 0 < a n := by
  let k := Nat.log 2 ((n + 1) / 3)
  have hk : 4 ≤ k := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((n + 1) / 3)
    by_contra! hn'
    have hp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).2 (show k + 1 ≤ 4 by omega)
    change (n + 1) / 3 < 2 ^ (k + 1) at h
    norm_num at hp
    omega
  have hp : 3 * 2 ^ k ≤ n + 1 := by
    have h := Nat.pow_log_le_self 2 (show (n + 1) / 3 ≠ 0 by omega)
    change 2 ^ k ≤ (n + 1) / 3 at h
    omega
  have hp' : (3 : ℤ) * 2 ^ k ≤ (n : ℤ) + 1 := by exact_mod_cast hp
  have he : excluded (n + 1) ≤ (k : ℤ) + 1 := excluded_bound _
  have he₀ : 0 ≤ excluded (n + 1) := sum_nonneg fun i _ => f_nonneg i
  have he₂ : excluded (n + 1) ^ 2 ≤ ((k : ℤ) + 1) ^ 2 :=
    pow_le_pow_left₀ he₀ he 2
  have hb := exponential_bound k hk
  have hd := difference_bound n
  linarith

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem smallCheck : ∀ n : Fin 47, count (n.val + 1) > count n.val := by
  decide +kernel

end OMA.A359264Proof

open OMA.A359264Proof OMA.S_oeis_a359264 in
theorem OMA.solution : type_of% @OMA.S_oeis_a359264.main := by
  intro n
  by_cases h : 48 ≤ n + 1
  · exact large n h
  · have hs := smallCheck ⟨n, by omega⟩
    change count (n + 1) > count n at hs
    rw [count_eq, count_eq] at hs
    unfold a
    omega
