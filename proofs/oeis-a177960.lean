import OMAStatements.S_oeis_a177960
import Mathlib

open Polynomial

/-- Binary digits are unique. -/
theorem OMA.bin_inj (N : ℕ) : ∀ (a b : ℕ → ℕ), (∀ j, a j < 2) → (∀ j, b j < 2) →
    ∑ j ∈ Finset.range N, a j * 2 ^ j = ∑ j ∈ Finset.range N, b j * 2 ^ j →
    ∀ j, j < N → a j = b j := by
  induction N with
  | zero => intro a b _ _ _ j hj; omega
  | succ N ih =>
    intro a b ha hb h j hj
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at h
    have h1 : ∀ c : ℕ → ℕ, ∑ k ∈ Finset.range N, c (k + 1) * 2 ^ (k + 1)
        = 2 * ∑ k ∈ Finset.range N, c (k + 1) * 2 ^ k := by
      intro c
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h1 a, h1 b] at h
    simp only [pow_zero, mul_one] at h
    have ha0 := ha 0
    have hb0 := hb 0
    have h0 : a 0 = b 0 := by omega
    have hs : ∑ k ∈ Finset.range N, a (k + 1) * 2 ^ k = ∑ k ∈ Finset.range N, b (k + 1) * 2 ^ k := by
      omega
    cases j with
    | zero => exact h0
    | succ j =>
      exact ih (fun k => a (k + 1)) (fun k => b (k + 1)) (fun k => ha _) (fun k => hb _) hs j
        (by omega)

theorem OMA.map_eq_of_coeff (P Q : ℕ[X]) (h : ∀ j, P.coeff j % 2 = Q.coeff j % 2) :
    P.map (Nat.castRingHom (ZMod 2)) = Q.map (Nat.castRingHom (ZMod 2)) := by
  ext j
  simp only [coeff_map, eq_natCast]
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (h j)

theorem OMA.coeff_of_map_eq (P Q : ℕ[X])
    (h : P.map (Nat.castRingHom (ZMod 2)) = Q.map (Nat.castRingHom (ZMod 2))) (j : ℕ) :
    P.coeff j % 2 = Q.coeff j % 2 := by
  have := congrArg (fun p => coeff p j) h
  simp only [coeff_map, eq_natCast] at this
  exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp this

theorem OMA.deg_le (m n : ℕ) :
    ((∑ i ∈ Finset.range m, (X : ℕ[X]) ^ i) ^ n).natDegree ≤ n * (m - 1) := by
  refine natDegree_pow_le.trans (Nat.mul_le_mul_left n ?_)
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  have := Finset.mem_range.mp hi
  exact (natDegree_X_pow_le i).trans (by omega)

theorem OMA.rowNum_eq (m n K : ℕ) (hK : n * (m - 1) + 1 ≤ K) :
    OMA.S_oeis_a177960.rowNum m n = ∑ j ∈ Finset.range K,
      (((∑ i ∈ Finset.range m, (X : ℕ[X]) ^ i) ^ n).coeff j % 2) * 2 ^ j := by
  unfold OMA.S_oeis_a177960.rowNum
  apply Finset.sum_subset (Finset.range_mono hK)
  intro j _ hj
  have hj2 : n * (m - 1) < j := by
    simp only [Finset.mem_range, not_lt] at hj; omega
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (OMA.deg_le m n) hj2)]
  simp

theorem OMA.rowNum_inj (m n m1 n1 : ℕ)
    (h : OMA.S_oeis_a177960.rowNum m n = OMA.S_oeis_a177960.rowNum m1 n1) :
    ((∑ i ∈ Finset.range m, (X : ℕ[X]) ^ i) ^ n).map (Nat.castRingHom (ZMod 2)) =
    ((∑ i ∈ Finset.range m1, (X : ℕ[X]) ^ i) ^ n1).map (Nat.castRingHom (ZMod 2)) := by
  apply OMA.map_eq_of_coeff
  intro j
  have hK1 : n * (m - 1) + 1 ≤ n * (m - 1) + 1 + (n1 * (m1 - 1) + 1) + (j + 1) := by omega
  have hK2 : n1 * (m1 - 1) + 1 ≤ n * (m - 1) + 1 + (n1 * (m1 - 1) + 1) + (j + 1) := by omega
  rw [OMA.rowNum_eq m n _ hK1, OMA.rowNum_eq m1 n1 _ hK2] at h
  exact OMA.bin_inj _ _ _ (fun _ => Nat.mod_lt _ (by norm_num)) (fun _ => Nat.mod_lt _ (by norm_num))
    h j (by omega)

theorem OMA.geom_two_pow (k : ℕ) :
    (∑ i ∈ Finset.range (2 ^ k), (X : (ZMod 2)[X]) ^ i) = (X + 1) ^ (2 ^ k - 1) := by
  have h1 : (∑ i ∈ Finset.range (2 ^ k), (X : (ZMod 2)[X]) ^ i) * (X - 1) = X ^ (2 ^ k) - 1 :=
    geom_sum_mul X (2 ^ k)
  have h2 : (X : (ZMod 2)[X]) ^ (2 ^ k) - 1 = (X - 1) ^ (2 ^ k) := by
    rw [sub_pow_char_pow, one_pow]
  have h3 : (X - 1 : (ZMod 2)[X]) ^ (2 ^ k) = (X - 1) ^ (2 ^ k - 1) * (X - 1) := by
    rw [← pow_succ]
    congr 1
    have := Nat.one_le_two_pow (n := k)
    omega
  have h4 : (X - 1 : (ZMod 2)[X]) ≠ 0 := by
    have := X_sub_C_ne_zero (1 : ZMod 2)
    rwa [C_1] at this
  have h5 : (X + 1 : (ZMod 2)[X]) = X - 1 := (CharTwo.sub_eq_add X 1).symm
  rw [h5]
  exact mul_right_cancel₀ h4 (by rw [h1, h2, h3])

theorem OMA.two_pow_of_eq (m n s : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (h : (X ^ m - C 1 : (ZMod 2)[X]) ^ n = (X - C 1) ^ s) : ∃ a, m = 2 ^ a := by
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by omega)
  refine ⟨a, ?_⟩
  have hbpos : 1 ≤ b := hb.pos
  have h1 : (X ^ (2 ^ a * b) - C 1 : (ZMod 2)[X]) = (X ^ b - C 1) ^ (2 ^ a) := by
    rw [sub_pow_char_pow, ← pow_mul, ← C_pow, one_pow, mul_comm]
  have hdvd : (X ^ b - C 1 : (ZMod 2)[X]) ∣ (X - C 1) ^ s := by
    rw [← h, h1, ← pow_mul]
    exact dvd_pow_self _ (by positivity)
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow (prime_X_sub_C (1 : ZMod 2)) s).mp hdvd
  have heq : (X ^ b - C 1 : (ZMod 2)[X]) = (X - C 1) ^ i :=
    eq_of_monic_of_associated (monic_X_pow_sub_C 1 (by omega)) ((monic_X_sub_C 1).pow i) hi
  have hdeg := congrArg natDegree heq
  rw [natDegree_X_pow_sub_C, natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
  subst hdeg
  by_contra hne
  have hb1 : b ≠ 1 := by rintro rfl; simp at hne
  have hc := congrArg (fun p => coeff p 1) heq
  have hx : (X - C 1 : (ZMod 2)[X]) = X + 1 := by
    rw [C_1]; exact CharTwo.sub_eq_add X 1
  rw [hx, coeff_X_add_one_pow, Nat.choose_one_right] at hc
  rw [coeff_sub, coeff_X_pow, coeff_C] at hc
  have hb2 : (b : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hb
  rw [hb2] at hc
  simp [hb1.symm] at hc

theorem OMA.alg (t m n : ℕ) (hm : 3 ≤ m)
    (h : (∑ i ∈ Finset.range 2, (X : (ZMod 2)[X]) ^ i) ^ t
      = (∑ i ∈ Finset.range m, (X : (ZMod 2)[X]) ^ i) ^ n) :
    ∃ m1 k : ℕ, 2 ≤ k ∧ t = m1 * (2 ^ k - 1) := by
  have h2 : (∑ i ∈ Finset.range 2, (X : (ZMod 2)[X]) ^ i) = X - C 1 := by
    rw [C_1, CharTwo.sub_eq_add]
    simp [Finset.sum_range_succ, add_comm]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [h2, pow_zero] at h
    have hd := congrArg natDegree h
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_one] at hd
    exact ⟨0, 2, le_refl _, by omega⟩
  · have h3 : (X - C 1 : (ZMod 2)[X]) ^ (t + n) = (X ^ m - C 1) ^ n := by
      rw [pow_add, ← h2, h, ← mul_pow, h2]
      congr 1
      rw [C_1]
      exact geom_sum_mul X m
    obtain ⟨a, hma⟩ := OMA.two_pow_of_eq m n (t + n) (by omega) hn h3.symm
    have hdeg := congrArg natDegree h3
    rw [natDegree_pow, natDegree_pow, natDegree_X_sub_C, natDegree_X_pow_sub_C, mul_one] at hdeg
    refine ⟨n, a, ?_, ?_⟩
    · by_contra hlt
      have h1 : a ≤ 1 := by omega
      have h2 : 2 ^ a ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
      omega
    · subst hma
      rw [Nat.mul_sub_one]
      exact Nat.eq_sub_of_add_eq hdeg

theorem OMA.solution : type_of% @OMA.S_oeis_a177960.main := by
  intro x
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨⟨t, rfl⟩, ?_⟩
    rintro ⟨m, hm, n, hx⟩
    apply ht
    have h := OMA.rowNum_inj 2 t m n hx
    simp only [Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_X] at h
    exact OMA.alg t m n hm h
  · rintro ⟨⟨t, rfl⟩, hno⟩
    refine ⟨t, ?_, rfl⟩
    rintro ⟨m1, k, hk, rfl⟩
    apply hno
    refine ⟨2 ^ k, ?_, m1, ?_⟩
    · calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    · unfold OMA.S_oeis_a177960.rowNum
      have hr : m1 * (2 ^ k - 1) * (2 - 1) + 1 = m1 * (2 ^ k - 1) + 1 := by simp
      rw [hr]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply OMA.coeff_of_map_eq
      simp only [Polynomial.map_pow, Polynomial.map_sum, Polynomial.map_X]
      rw [OMA.geom_two_pow, ← pow_mul, mul_comm]
      congr 1
      simp [Finset.sum_range_succ, add_comm]
