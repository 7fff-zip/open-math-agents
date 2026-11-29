import OMAStatements.S_oeis_a392135

namespace A392135Aux
open OMA.S_oeis_a392135

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def v (k : ℕ) : ℤ := (padicValNat 5 k : ℤ)

def b (n : ℕ) : ℤ := ∑ x ∈ Finset.range n, (4 * ((x : ℤ) + 1) - 2 * n - 1) * v (x + 1)

def S (n : ℕ) : ℤ := ∑ x ∈ Finset.range n, v (x + 1)

theorem sum_Icc_range (f : ℕ → ℤ) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 j, f i = ∑ x ∈ Finset.range j, f (x + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

theorem padicValRat_prod (s : Finset ℕ) (f : ℕ → ℚ) (hf : ∀ k ∈ s, f k ≠ 0) :
    padicValRat 5 (∏ k ∈ s, f k) = ∑ k ∈ s, padicValRat 5 (f k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have h1 : f x ≠ 0 := hf x (Finset.mem_insert_self x s)
    have h2 : ∏ k ∈ s, f k ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k hk => hf k (Finset.mem_insert_of_mem hk)
    rw [padicValRat.mul h1 h2, ih fun k hk => hf k (Finset.mem_insert_of_mem hk)]

theorem a_eq (n : ℕ) : a n = b n := by
  unfold a A391956
  rw [padicValRat_prod]
  · rw [sum_Icc_range]
    unfold b
    apply Finset.sum_congr rfl
    intro x _
    rw [padicValRat.zpow, padicValRat.of_nat]
    unfold v
    push_cast
    ring
  · intro k hk
    have : (k : ℚ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      exact_mod_cast (by omega : k ≠ 0)
    exact zpow_ne_zero _ this

theorem vshift {e A i : ℕ} (hA : 5 ^ e ∣ A) (hi0 : 0 < i) (hi : i < 5 ^ e) :
    v (A + i) = v i := by
  obtain ⟨w, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) 5 (by norm_num)
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hw : w < e := by
    have h1 : 5 ^ w ≤ 5 ^ w * u := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0)
    have h2 : 5 ^ w < 5 ^ e := lt_of_le_of_lt h1 hi
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h2
  obtain ⟨c, rfl⟩ := hA
  have hsplit : 5 ^ e * c + 5 ^ w * u = 5 ^ w * (5 ^ (e - w) * c + u) := by
    rw [mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hw.le]
  have hnd : ¬ 5 ∣ 5 ^ (e - w) * c + u := by
    intro h
    apply hu
    have : 5 ∣ 5 ^ (e - w) * c := Dvd.dvd.mul_right (dvd_pow_self 5 (by omega)) c
    exact (Nat.dvd_add_right this).mp h
  unfold v
  rw [hsplit, padicValNat.mul (by positivity) (by intro h; apply hnd; rw [h]; exact dvd_zero 5),
    padicValNat.mul (by positivity) hu0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, padicValNat.eq_zero_of_not_dvd hu]

theorem block {A B : ℕ} (h : ∀ i, 0 < i → i ≤ B → v (A + i) = v i) :
    b (A + B) = b A + b B + 2 * A * S B - 2 * B * S A ∧ S (A + B) = S A + S B := by
  have hv : ∀ x ∈ Finset.range B, v (A + x + 1) = v (x + 1) := by
    intro x hx
    have := Finset.mem_range.mp hx
    rw [add_assoc]; exact h (x + 1) (by omega) (by omega)
  constructor
  · unfold b S
    rw [Finset.sum_range_add]
    have e1 : ∑ x ∈ Finset.range A, (4 * ((x : ℤ) + 1) - 2 * ((A + B : ℕ) : ℤ) - 1) * v (x + 1) =
        ∑ x ∈ Finset.range A, (4 * ((x : ℤ) + 1) - 2 * (A : ℤ) - 1) * v (x + 1) -
          2 * B * ∑ x ∈ Finset.range A, v (x + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro x _; push_cast; ring
    have e2 : ∑ x ∈ Finset.range B,
        (4 * (((A + x : ℕ) : ℤ) + 1) - 2 * ((A + B : ℕ) : ℤ) - 1) * v (A + x + 1) =
        ∑ x ∈ Finset.range B, (4 * ((x : ℤ) + 1) - 2 * (B : ℤ) - 1) * v (x + 1) +
          2 * A * ∑ x ∈ Finset.range B, v (x + 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro x hx; rw [hv x hx]; push_cast; ring
    rw [e1, e2]; ring
  · unfold S
    rw [Finset.sum_range_add, Finset.sum_congr rfl hv]

theorem S_succ (n : ℕ) : S (n + 1) = S n + v (n + 1) := by
  unfold S; rw [Finset.sum_range_succ]

theorem v_mul_pow (t e : ℕ) (ht : 0 < t) : v (t * 5 ^ e) = v t + e := by
  unfold v
  rw [padicValNat.mul (by omega) (by positivity), padicValNat.prime_pow]
  push_cast; ring

theorem v_small (t : ℕ) (h0 : 0 < t) (h5 : t < 5) : v t = 0 := by
  unfold v
  rw [padicValNat.eq_zero_of_not_dvd (by omega)]
  simp

theorem v_pow (e : ℕ) : v (5 ^ e) = e := by
  have := v_mul_pow 1 e (by norm_num)
  rw [one_mul] at this
  rw [this]; unfold v; simp

/-- multiples `t * 5^e` with `t ≤ 4`. -/
theorem small_mul (e : ℕ) : ∀ t : ℕ, t ≤ 4 →
    b (t * 5 ^ e) = t * b (5 ^ e) ∧ S (t * 5 ^ e) = t * S (5 ^ e) := by
  intro t
  induction t with
  | zero => intro _; simp [b, S]
  | succ t ih =>
    intro ht
    obtain ⟨ihb, ihS⟩ := ih (by omega)
    have hcond : ∀ i, 0 < i → i ≤ 5 ^ e → v (t * 5 ^ e + i) = v i := by
      intro i hi0 hi
      rcases Nat.lt_or_ge i (5 ^ e) with hlt | hge
      · exact vshift (Dvd.intro_left t rfl) hi0 hlt
      · have : i = 5 ^ e := le_antisymm hi hge
        subst this
        rw [show t * 5 ^ e + 5 ^ e = (t + 1) * 5 ^ e by ring, v_mul_pow _ _ (by omega),
          v_small (t + 1) (by omega) (by omega), v_pow]
        ring
    obtain ⟨hb, hS⟩ := block hcond
    rw [show (t + 1) * 5 ^ e = t * 5 ^ e + 5 ^ e by ring, hb, hS, ihb, ihS]
    push_cast
    constructor <;> ring

theorem S_jpow (m : ℕ) : ∀ j : ℕ, S (j * 5 ^ m) = j * S (5 ^ m) + S j := by
  intro j
  induction j with
  | zero => simp [S]
  | succ j ih =>
    have hB : ∀ i, 0 < i → i ≤ 5 ^ m - 1 → v (j * 5 ^ m + i) = v i := by
      intro i hi0 hi
      exact vshift (Dvd.intro_left j rfl) hi0 (by have := Nat.one_le_pow m 5 (by norm_num); omega)
    obtain ⟨_, hS⟩ := block hB
    have hp : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by norm_num)
    have e1 : (j + 1) * 5 ^ m = (j * 5 ^ m + (5 ^ m - 1)) + 1 := by
      rw [add_mul, one_mul]; omega
    have e2 : S (5 ^ m) = S (5 ^ m - 1) + m := by
      conv_lhs => rw [show 5 ^ m = (5 ^ m - 1) + 1 by omega]
      rw [S_succ, show 5 ^ m - 1 + 1 = 5 ^ m by omega, v_pow]
    rw [e1, S_succ, hS, ih, show j * 5 ^ m + (5 ^ m - 1) + 1 = (j + 1) * 5 ^ m by
      rw [add_mul, one_mul]; omega, v_mul_pow _ _ (by omega), S_succ (j), e2]
    push_cast; ring

theorem S_five : S 5 = 1 := by
  have h : v 5 = 1 := by
    have := v_pow 1; simpa using this
  simp [S, Finset.sum_range_succ, h, v_small]

theorem A055457_eq (i : ℕ) (hi : 0 < i) : (A055457 i : ℤ) = 1 + v i := by
  unfold A055457 v
  rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
  push_cast; ring

end A392135Aux

open OMA.S_oeis_a392135 A392135Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a392135.main := by
  constructor
  · intro m j k hm hk0 hk5
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hcond : ∀ i, 0 < i → i ≤ 5 ^ m' * k → v (j * 5 ^ (m' + 1) + i) = v i := by
      intro i hi0 hi
      apply vshift (Dvd.intro_left j rfl) hi0
      have : 5 ^ m' * k < 5 ^ (m' + 1) := by
        rw [pow_succ]; exact Nat.mul_lt_mul_of_pos_left hk5 (by positivity)
      omega
    obtain ⟨hb, _⟩ := block hcond
    obtain ⟨hbk, hSk⟩ := small_mul m' k (by omega)
    have hSA := S_jpow (m' + 1) j
    have h5 := S_jpow m' 5
    rw [S_five, show 5 * 5 ^ m' = 5 ^ (m' + 1) by ring] at h5
    have hsum : ∑ i ∈ Finset.Icc 1 j, (A055457 i : ℤ) = j + S j := by
      rw [sum_Icc_range]
      unfold S
      rw [Finset.sum_congr rfl (fun x _ => A055457_eq (x + 1) (by omega)), Finset.sum_add_distrib]
      simp
    rw [a_eq, a_eq, a_eq, hsum, hb, mul_comm (5 ^ m') k, hbk, hSk, hSA, h5]
    rw [mul_comm k (5 ^ m')]
    push_cast
    ring
  · intro m j _ hj
    rw [a_eq, a_eq]
    exact (small_mul m j (by omega)).1

-- The statement statements/oeis-a392135.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
