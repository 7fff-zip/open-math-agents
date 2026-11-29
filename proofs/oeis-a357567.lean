import OMAStatements.S_oeis_a357567

namespace OMA.S_oeis_a357567

namespace Proof

private lemma choose_mul_succ_left (n k : ℕ) :
    (n + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
  by_cases hkn : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial hkn
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k + 1 ≤ n + 1)
    rw [show n + 1 - (k + 1) = n - k by omega] at h2
    have hfac1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hfac2 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have heq : ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial) =
        ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by
      calc ((n + 1) * n.choose k) * (k.factorial * (n - k).factorial)
          = (n + 1) * (n.choose k * k.factorial * (n - k).factorial) := by ring
        _ = (n + 1) * n.factorial := by rw [h1]
        _ = (n + 1).factorial := hfac1.symm
        _ = (n + 1).choose (k + 1) * (k + 1).factorial * (n - k).factorial := h2.symm
        _ = (n + 1).choose (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by rw [hfac2]
        _ = ((n + 1).choose (k + 1) * (k + 1)) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))) heq
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

private lemma choose_succ_mul (n k : ℕ) :
    (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
  by_cases h : k + 1 ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial h
    have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
    have hfac1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hfac2 : (n - k).factorial = (n - k) * (n - (k + 1)).factorial := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    have heq : ((k + 1) * n.choose (k + 1)) * (k.factorial * (n - (k + 1)).factorial) =
        ((n - k) * n.choose k) * (k.factorial * (n - (k + 1)).factorial) := by
      calc ((k + 1) * n.choose (k + 1)) * (k.factorial * (n - (k + 1)).factorial)
          = n.choose (k + 1) * ((k + 1) * k.factorial) * (n - (k + 1)).factorial := by ring
        _ = n.choose (k + 1) * (k + 1).factorial * (n - (k + 1)).factorial := by rw [hfac1]
        _ = n.factorial := h1
        _ = n.choose k * k.factorial * (n - k).factorial := h2.symm
        _ = n.choose k * k.factorial * ((n - k) * (n - (k + 1)).factorial) := by rw [hfac2]
        _ = ((n - k) * n.choose k) * (k.factorial * (n - (k + 1)).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - (k + 1)))) heq
  · rcases eq_or_lt_of_le (show n ≤ k by omega) with rfl | hlt
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.sub_self]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt hlt]; simp

private lemma choose_mul_three_prod_eq : ∀ B A : ℕ, B ≤ A →
    (3 * A).choose (3 * B) * ∏ m ∈ Finset.range B, ((3 * m + 1) * (3 * m + 2)) =
      A.choose B * ∏ m ∈ Finset.range B, ((3 * A - 3 * m - 1) * (3 * A - 3 * m - 2)) := by
  intro B
  induction B with
  | zero => intro A _; simp
  | succ B ih =>
      intro A hBA
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have h31 := choose_succ_mul (3 * A) (3 * B + 2)
      have h32 := choose_succ_mul (3 * A) (3 * B + 1)
      have h33 := choose_succ_mul (3 * A) (3 * B)
      have h1 := choose_succ_mul A B
      have hstep3 : 3 * (B + 1) * ((3 * B + 1) * (3 * B + 2)) * (3 * A).choose (3 * (B + 1)) =
          3 * (A - B) * ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2)) * (3 * A).choose (3 * B) := by
        have e1 : 3 * (B + 1) = (3 * B + 2) + 1 := by omega
        have e2 : 3 * A - (3 * B + 2) = 3 * A - 3 * B - 2 := by omega
        have e3 : 3 * A - (3 * B + 1) = 3 * A - 3 * B - 1 := by omega
        have e4 : 3 * A - 3 * B = 3 * (A - B) := by omega
        rw [← e1, e2] at h31
        rw [e3] at h32
        rw [e4] at h33
        calc 3 * (B + 1) * ((3 * B + 1) * (3 * B + 2)) * (3 * A).choose (3 * (B + 1))
            = (3 * B + 1) * (3 * B + 2) * (3 * (B + 1) * (3 * A).choose (3 * (B + 1))) := by ring
          _ = (3 * B + 1) * (3 * B + 2) * ((3 * A - 3 * B - 2) * (3 * A).choose (3 * B + 2)) := by rw [h31]
          _ = (3 * A - 3 * B - 2) * (3 * B + 1) * ((3 * B + 2) * (3 * A).choose (3 * B + 2)) := by ring
          _ = (3 * A - 3 * B - 2) * (3 * B + 1) * ((3 * A - 3 * B - 1) * (3 * A).choose (3 * B + 1)) := by rw [h32]
          _ = (3 * A - 3 * B - 2) * (3 * A - 3 * B - 1) * ((3 * B + 1) * (3 * A).choose (3 * B + 1)) := by ring
          _ = (3 * A - 3 * B - 2) * (3 * A - 3 * B - 1) * (3 * (A - B) * (3 * A).choose (3 * B)) := by rw [h33]
          _ = 3 * (A - B) * ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2)) * (3 * A).choose (3 * B) := by ring
      have hstep : (B + 1) * ((3 * B + 1) * (3 * B + 2)) * (3 * A).choose (3 * (B + 1)) =
          (A - B) * ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2)) * (3 * A).choose (3 * B) := by
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 3) (by linarith)
      have hmul : (B + 1) * ((3 * A).choose (3 * (B + 1)) *
            ((∏ m ∈ Finset.range B, ((3 * m + 1) * (3 * m + 2))) * ((3 * B + 1) * (3 * B + 2)))) =
          (B + 1) * (A.choose (B + 1) *
            ((∏ m ∈ Finset.range B, ((3 * A - 3 * m - 1) * (3 * A - 3 * m - 2))) *
              ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2)))) := by
        calc (B + 1) * ((3 * A).choose (3 * (B + 1)) *
              ((∏ m ∈ Finset.range B, ((3 * m + 1) * (3 * m + 2))) * ((3 * B + 1) * (3 * B + 2))))
            = ((B + 1) * ((3 * B + 1) * (3 * B + 2)) * (3 * A).choose (3 * (B + 1))) *
                (∏ m ∈ Finset.range B, ((3 * m + 1) * (3 * m + 2))) := by ring
          _ = ((A - B) * ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2)) * (3 * A).choose (3 * B)) *
                (∏ m ∈ Finset.range B, ((3 * m + 1) * (3 * m + 2))) := by rw [hstep]
          _ = (A - B) * ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2)) *
                ((3 * A).choose (3 * B) * ∏ m ∈ Finset.range B, ((3 * m + 1) * (3 * m + 2))) := by ring
          _ = (A - B) * ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2)) *
                (A.choose B * ∏ m ∈ Finset.range B, ((3 * A - 3 * m - 1) * (3 * A - 3 * m - 2))) := by
              rw [ih A (by omega)]
          _ = ((A - B) * A.choose B) *
                ((∏ m ∈ Finset.range B, ((3 * A - 3 * m - 1) * (3 * A - 3 * m - 2))) *
                  ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2))) := by ring
          _ = ((B + 1) * A.choose (B + 1)) *
                ((∏ m ∈ Finset.range B, ((3 * A - 3 * m - 1) * (3 * A - 3 * m - 2))) *
                  ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2))) := by rw [← h1]
          _ = (B + 1) * (A.choose (B + 1) *
                ((∏ m ∈ Finset.range B, ((3 * A - 3 * m - 1) * (3 * A - 3 * m - 2))) *
                  ((3 * A - 3 * B - 1) * (3 * A - 3 * B - 2)))) := by ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos B) hmul

private lemma block_three_zmod81 (a t : ZMod 81) :
    ((3 * (3 * t) + 1) * (3 * (3 * t) + 2) - 27 * a * (2 * (3 * t) + 1)) *
    ((3 * (3 * t + 1) + 1) * (3 * (3 * t + 1) + 2) - 27 * a * (2 * (3 * t + 1) + 1)) *
    ((3 * (3 * t + 2) + 1) * (3 * (3 * t + 2) + 2) - 27 * a * (2 * (3 * t + 2) + 1)) =
    ((3 * (3 * t) + 1) * (3 * (3 * t) + 2)) *
    ((3 * (3 * t + 1) + 1) * (3 * (3 * t + 1) + 2)) *
    ((3 * (3 * t + 2) + 1) * (3 * (3 * t + 2) + 2)) := by
  have h81 : (81 : ZMod 81) = 0 := by decide
  set X : ZMod 81 := 27 * a
  have hX3 : X * 3 = 0 := by
    dsimp [X]
    linear_combination a * h81
  have hX2 : X * X = 0 := by
    dsimp [X]
    linear_combination 9 * a ^ 2 * h81
  set f0 : ZMod 81 := (3 * (3 * t) + 1) * (3 * (3 * t) + 2)
  set f1 : ZMod 81 := (3 * (3 * t + 1) + 1) * (3 * (3 * t + 1) + 2)
  set f2 : ZMod 81 := (3 * (3 * t + 2) + 1) * (3 * (3 * t + 2) + 2)
  have hf0 : X * f0 = 2 * X := by
    dsimp [f0]
    linear_combination (27 * t ^ 2 + 9 * t) * hX3
  have hf1 : X * f1 = 2 * X := by
    dsimp [f1]
    linear_combination (27 * t ^ 2 + 27 * t + 6) * hX3
  have hf2 : X * f2 = 2 * X := by
    dsimp [f2]
    linear_combination (27 * t ^ 2 + 45 * t + 18) * hX3
  have hlin : X * (f1 * f2 * (2 * (3 * t) + 1) + f0 * f2 * (2 * (3 * t + 1) + 1) +
      f0 * f1 * (2 * (3 * t + 2) + 1)) = 0 := by
    have h1 : X * f1 * f2 = 4 * X := by rw [hf1, show 2 * X * f2 = 2 * (X * f2) by ring, hf2]; ring
    have h2 : X * f0 * f2 = 4 * X := by rw [hf0, show 2 * X * f2 = 2 * (X * f2) by ring, hf2]; ring
    have h3 : X * f0 * f1 = 4 * X := by rw [hf0, show 2 * X * f1 = 2 * (X * f1) by ring, hf1]; ring
    linear_combination
      (2 * (3 * t) + 1) * h1 + (2 * (3 * t + 1) + 1) * h2 + (2 * (3 * t + 2) + 1) * h3 +
      4 * (6 * t + 3) * hX3
  change (f0 - X * (2 * (3 * t) + 1)) * (f1 - X * (2 * (3 * t + 1) + 1)) *
      (f2 - X * (2 * (3 * t + 2) + 1)) = f0 * f1 * f2
  linear_combination
    -hlin +
    (f0 * (2 * (3 * t + 1) + 1) * (2 * (3 * t + 2) + 1) +
      f1 * (2 * (3 * t) + 1) * (2 * (3 * t + 2) + 1) +
      f2 * (2 * (3 * t) + 1) * (2 * (3 * t + 1) + 1)) * hX2 -
    X * (2 * (3 * t) + 1) * (2 * (3 * t + 1) + 1) * (2 * (3 * t + 2) + 1) * hX2

private lemma prod_three_block_zmod81 (a : ℕ) : ∀ b : ℕ,
    (∏ m ∈ Finset.range (3 * b),
      ((3 * (m : ZMod 81) + 1) * (3 * (m : ZMod 81) + 2) - 27 * (a : ZMod 81) * (2 * (m : ZMod 81) + 1))) =
    ∏ m ∈ Finset.range (3 * b), ((3 * (m : ZMod 81) + 1) * (3 * (m : ZMod 81) + 2)) := by
  intro b
  induction b with
  | zero => simp
  | succ b ih =>
      rw [show 3 * (b + 1) = 3 * b + 3 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        ih]
      have hb := block_three_zmod81 (a : ZMod 81) (b : ZMod 81)
      push_cast
      linear_combination (∏ m ∈ Finset.range (3 * b), ((3 * (m : ZMod 81) + 1) * (3 * (m : ZMod 81) + 2))) * hb

private lemma isUnit_prod_range_zmod81 : ∀ k : ℕ,
    IsUnit (∏ m ∈ Finset.range k, ((3 * (m : ZMod 81) + 1) * (3 * (m : ZMod 81) + 2))) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ]
      refine ih.mul (IsUnit.mul ?_ ?_)
      · have h1 : ((3 * k + 1 : ℕ) : ZMod 81) = 3 * (k : ZMod 81) + 1 := by push_cast; ring
        rw [← h1, ZMod.isUnit_iff_coprime]
        have hcop : Nat.Coprime (3 * k + 1) 3 := by
          rw [Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
        exact hcop.pow_right 4
      · have h2 : ((3 * k + 2 : ℕ) : ZMod 81) = 3 * (k : ZMod 81) + 2 := by push_cast; ring
        rw [← h2, ZMod.isUnit_iff_coprime]
        have hcop : Nat.Coprime (3 * k + 2) 3 := by
          rw [Nat.coprime_comm]; exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
        exact hcop.pow_right 4

private lemma choose_mul_three_zmod81 {a b : ℕ} (hba : b ≤ a) :
    ((3 * (3 * a)).choose (3 * (3 * b)) : ZMod 81) = ((3 * a).choose (3 * b) : ZMod 81) := by
  have heq := congrArg (Nat.cast (R := ZMod 81)) (choose_mul_three_prod_eq (3 * b) (3 * a) (by omega))
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_ofNat] at heq
  have hrhs : (∏ m ∈ Finset.range (3 * b),
        (((3 * (3 * a) - 3 * m - 1 : ℕ) : ZMod 81) * ((3 * (3 * a) - 3 * m - 2 : ℕ) : ZMod 81))) =
      ∏ m ∈ Finset.range (3 * b), ((3 * (m : ZMod 81) + 1) * (3 * (m : ZMod 81) + 2)) := by
    have hterm : ∀ m ∈ Finset.range (3 * b),
        (((3 * (3 * a) - 3 * m - 1 : ℕ) : ZMod 81) * ((3 * (3 * a) - 3 * m - 2 : ℕ) : ZMod 81)) =
        ((3 * (m : ZMod 81) + 1) * (3 * (m : ZMod 81) + 2) - 27 * (a : ZMod 81) * (2 * (m : ZMod 81) + 1)) := by
      intro m hm
      rw [Finset.mem_range] at hm
      have hint : (((3 * (3 * a) - 3 * m - 1 : ℕ) : ℤ) * ((3 * (3 * a) - 3 * m - 2 : ℕ) : ℤ)) -
          (((3 * (m : ℤ) + 1) * (3 * (m : ℤ) + 2)) - 27 * (a : ℤ) * (2 * (m : ℤ) + 1)) =
          81 * ((a : ℤ) ^ 2) := by
        have s1 : ((3 * (3 * a) - 3 * m - 1 : ℕ) : ℤ) = 9 * a - 3 * m - 1 := by omega
        have s2 : ((3 * (3 * a) - 3 * m - 2 : ℕ) : ℤ) = 9 * a - 3 * m - 2 := by omega
        rw [s1, s2]; ring
      have hc := congrArg (Int.cast (R := ZMod 81)) hint
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat] at hc
      rw [show (81 : ZMod 81) = 0 by decide, zero_mul] at hc
      exact sub_eq_zero.mp hc
    rw [Finset.prod_congr rfl hterm, prod_three_block_zmod81]
  rw [hrhs] at heq
  exact (isUnit_prod_range_zmod81 (3 * b)).mul_right_cancel heq

private lemma choose_pow_three_zmod81 (c d : ℕ) (hdc : d ≤ c) :
    ∀ k : ℕ, 1 ≤ k → ((c * 3 ^ k).choose (d * 3 ^ k) : ZMod 81) = ((c * 3).choose (d * 3) : ZMod 81) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le (show 0 ≤ k by omega) with rfl | hkpos
      · simp
      · have h1 : c * 3 ^ (k + 1) = 3 * (3 * (c * 3 ^ (k - 1))) := by
          conv_lhs => rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
          ring
        have h2 : d * 3 ^ (k + 1) = 3 * (3 * (d * 3 ^ (k - 1))) := by
          conv_lhs => rw [show k + 1 = (k - 1) + 2 by omega, pow_add]
          ring
        have h3 : 3 * (c * 3 ^ (k - 1)) = c * 3 ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        have h4 : 3 * (d * 3 ^ (k - 1)) = d * 3 ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [h1, h2, choose_mul_three_zmod81 (Nat.mul_le_mul_right _ hdc), h3, h4]
        exact ih hkpos

private lemma nine_dvd_choose_pow10 {k : ℕ} (hk : k ≤ 3 ^ 10) (hnd : ¬ 3 ^ 9 ∣ k) :
    9 ∣ (3 ^ 10).choose k := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hk0 : k ≠ 0 := fun h => hnd (h ▸ dvd_zero _)
  have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hmul : k * (3 ^ 10).choose k = 3 ^ 10 * (3 ^ 10 - 1).choose (k - 1) := by
    have h1 := choose_mul_succ_left (3 ^ 10 - 1) (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ 3 ^ 10), Nat.sub_add_cancel hkpos] at h1
    linarith
  have hc1 : (3 ^ 10).choose k ≠ 0 := (Nat.choose_pos hk).ne'
  have hc2 : (3 ^ 10 - 1).choose (k - 1) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hv := congrArg (padicValNat 3) hmul
  rw [padicValNat.mul hk0 hc1, padicValNat.mul (by norm_num) hc2,
    padicValNat.prime_pow 10] at hv
  have hvk : padicValNat 3 k < 9 := by
    by_contra hge
    exact hnd ((padicValNat_dvd_iff_le hk0).mpr (by omega))
  have hv2 : 2 ≤ padicValNat 3 ((3 ^ 10).choose k) := by omega
  simpa using (padicValNat_dvd_iff_le hc1).mpr hv2

private lemma sum_pow10_zmod81 (f : ℕ → ℤ)
    (hzero : ∀ k ∈ Finset.range (3 ^ 10 + 1), ¬ 3 ^ 9 ∣ k → (f k : ZMod 81) = 0) :
    ((∑ k ∈ Finset.range (3 ^ 10 + 1), f k : ℤ) : ZMod 81) =
      ∑ j ∈ Finset.range 4, (f (j * 3 ^ 9) : ZMod 81) := by
  rw [Int.cast_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.range (3 ^ 10 + 1)) (fun k => 3 ^ 9 ∣ k)]
  have h2 : ∑ k ∈ (Finset.range (3 ^ 10 + 1)).filter (fun k => ¬ 3 ^ 9 ∣ k), (f k : ZMod 81) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_filter] at hk
    exact hzero k hk.1 hk.2
  rw [h2, add_zero]
  symm
  refine Finset.sum_nbij (fun j => j * 3 ^ 9) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
    exact ⟨by omega, dvd_mul_left _ _⟩
  · intro a _ b _ hab; dsimp only at hab; omega
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    rcases hk.2 with ⟨j, rfl⟩
    exact ⟨j, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by ring⟩
  · intro _ _; rfl

private lemma A005259_pow10_zmod81 : (A005259 (3 ^ 10) : ZMod 81) = 68 := by
  unfold A005259
  rw [sum_pow10_zmod81]
  · have hterm : ∀ j ∈ Finset.range 4,
        ((((3 ^ 10).choose (j * 3 ^ 9) : ℤ) ^ 2 * ((3 ^ 10 + j * 3 ^ 9).choose (j * 3 ^ 9) : ℤ) ^ 2 : ℤ) : ZMod 81) =
        (((9).choose (j * 3) : ZMod 81) ^ 2 * ((9 + j * 3).choose (j * 3) : ZMod 81) ^ 2) := by
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have h1 : ((3 ^ 10).choose (j * 3 ^ 9) : ZMod 81) = ((9).choose (j * 3) : ZMod 81) := by
        have e1 : 3 ^ 10 = 3 * 3 ^ 9 := by norm_num
        rw [e1, choose_pow_three_zmod81 3 j (by omega) 9 (by omega)]
      have h2 : ((3 ^ 10 + j * 3 ^ 9).choose (j * 3 ^ 9) : ZMod 81) = ((9 + j * 3).choose (j * 3) : ZMod 81) := by
        have e1 : 3 ^ 10 + j * 3 ^ 9 = (3 + j) * 3 ^ 9 := by ring
        have e2 : (3 + j) * 3 = 9 + j * 3 := by ring
        rw [e1, choose_pow_three_zmod81 (3 + j) j (by omega) 9 (by omega), e2]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    decide
  · intro k hk hnd
    rw [Finset.mem_range] at hk
    have h9 := nine_dvd_choose_pow10 (by omega) hnd
    rcases h9 with ⟨m, hm⟩
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [hm, Nat.cast_mul, Nat.cast_ofNat]
    have : ((9 * (m : ZMod 81)) ^ 2) = 81 * (m : ZMod 81) ^ 2 := by ring
    rw [this, show (81 : ZMod 81) = 0 by decide, zero_mul, zero_mul]

private lemma A005258_pow10_zmod81 : (A005258 (3 ^ 10) : ZMod 81) = 66 := by
  unfold A005258
  rw [sum_pow10_zmod81]
  · have hterm : ∀ j ∈ Finset.range 4,
        ((((3 ^ 10).choose (j * 3 ^ 9) : ℤ) ^ 2 * ((3 ^ 10 + j * 3 ^ 9).choose (j * 3 ^ 9) : ℤ) : ℤ) : ZMod 81) =
        (((9).choose (j * 3) : ZMod 81) ^ 2 * ((9 + j * 3).choose (j * 3) : ZMod 81)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      have h1 : ((3 ^ 10).choose (j * 3 ^ 9) : ZMod 81) = ((9).choose (j * 3) : ZMod 81) := by
        have e1 : 3 ^ 10 = 3 * 3 ^ 9 := by norm_num
        rw [e1, choose_pow_three_zmod81 3 j (by omega) 9 (by omega)]
      have h2 : ((3 ^ 10 + j * 3 ^ 9).choose (j * 3 ^ 9) : ZMod 81) = ((9 + j * 3).choose (j * 3) : ZMod 81) := by
        have e1 : 3 ^ 10 + j * 3 ^ 9 = (3 + j) * 3 ^ 9 := by ring
        have e2 : (3 + j) * 3 = 9 + j * 3 := by ring
        rw [e1, choose_pow_three_zmod81 (3 + j) j (by omega) 9 (by omega), e2]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    decide
  · intro k hk hnd
    rw [Finset.mem_range] at hk
    have h9 := nine_dvd_choose_pow10 (by omega) hnd
    rcases h9 with ⟨m, hm⟩
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    rw [hm, Nat.cast_mul, Nat.cast_ofNat]
    have : ((9 * (m : ZMod 81)) ^ 2) = 81 * (m : ZMod 81) ^ 2 := by ring
    rw [this, show (81 : ZMod 81) = 0 by decide, zero_mul, zero_mul]

private theorem main_disproved : ¬ (Cong a ∧ Cong u ∧
    ∀ i j : ℕ, u (3 ^ i * 5 ^ j) ≡ 0 [ZMOD ((3 ^ i * 5 ^ j : ℕ) : ℤ) ^ 5]) := by
  rintro ⟨_, _, h4⟩
  have h10 := Int.modEq_zero_iff_dvd.mp (h4 10 0)
  simp only [pow_zero, mul_one, Nat.cast_pow, Nat.cast_ofNat] at h10
  have h46 : ((3 : ℤ) ^ 46) ∣ u (3 ^ 10) :=
    dvd_trans (show ((3 : ℤ) ^ 46) ∣ ((3 : ℤ) ^ 10) ^ 5 by
      rw [← pow_mul]; exact pow_dvd_pow 3 (by omega)) h10
  have hA8_mod : A005258 (3 ^ 10) ≡ 66 [ZMOD ((81 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff, A005258_pow10_zmod81]; decide
  rcases Int.modEq_iff_dvd.mp hA8_mod.symm with ⟨q, hq⟩
  have hA8_eq : A005258 (3 ^ 10) = 3 * (22 + 27 * q) := by
    simp only [Nat.cast_ofNat] at hq; linarith
  have hu_eq : u (3 ^ 10) = 3 ^ 42 * (A005259 (3 ^ 10) ^ 25 - 5 ^ 25 * (22 + 27 * q) ^ 42) := by
    unfold u
    rw [hA8_eq, mul_pow]
    ring
  rw [hu_eq] at h46
  have h81_dvd : (81 : ℤ) ∣ (A005259 (3 ^ 10) ^ 25 - 5 ^ 25 * (22 + 27 * q) ^ 42) := by
    have h46' : (3 : ℤ) ^ 42 * 81 ∣ (3 : ℤ) ^ 42 * (A005259 (3 ^ 10) ^ 25 - 5 ^ 25 * (22 + 27 * q) ^ 42) := by
      simpa [show (3 : ℤ) ^ 42 * 81 = 3 ^ 46 by norm_num] using h46
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ^ 42 ≠ 0)).mp h46'
  have hcube : ((22 + 27 * q : ℤ) : ZMod 81) ^ 3 = (22 : ZMod 81) ^ 3 := by
    have h81 : (81 : ZMod 81) = 0 := by decide
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    linear_combination (484 * (q : ZMod 81) + 594 * (q : ZMod 81) ^ 2 + 243 * (q : ZMod 81) ^ 3) * h81
  have hpow42 : ((22 + 27 * q : ℤ) : ZMod 81) ^ 42 = (22 : ZMod 81) ^ 42 := by
    rw [show (42 : ℕ) = 3 * 14 by norm_num, pow_mul, hcube, ← pow_mul]
  have hzero : ((A005259 (3 ^ 10) ^ 25 - 5 ^ 25 * (22 + 27 * q) ^ 42 : ℤ) : ZMod 81) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 81).mpr h81_dvd
  have hval : ((A005259 (3 ^ 10) ^ 25 - 5 ^ 25 * (22 + 27 * q) ^ 42 : ℤ) : ZMod 81) = 27 := by
    rw [Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_pow, Int.cast_pow,
      A005259_pow10_zmod81, hpow42]
    decide
  rw [hval] at hzero
  exact absurd hzero (by decide)

end Proof

end OMA.S_oeis_a357567

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a357567.main) :=
  OMA.S_oeis_a357567.Proof.main_disproved
