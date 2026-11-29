import OMAStatements.S_oeis_a285091

namespace OMA.S_oeis_a285091

open Filter Topology Finset

private lemma tm_zero : tm 0 = 0 := by
  simp [tm]

private lemma tm_le (n : ℕ) : tm n ≤ 1 := by
  dsimp [tm]
  omega

private lemma tm_even (m : ℕ) : tm (2 * m) = tm m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [tm]
  · have h2m : 0 < 2 * m := by omega
    have hdig : Nat.digits 2 (2 * m) = 0 :: Nat.digits 2 m := by
      rw [Nat.digits_def' (by decide : 1 < 2) h2m]
      simp [Nat.mul_div_right _ (by decide : 0 < 2)]
    dsimp [tm]
    rw [hdig, List.count_cons]
    simp

private lemma tm_odd (m : ℕ) : tm (2 * m + 1) = 1 - tm m := by
  have h2m : 0 < 2 * m + 1 := by omega
  have hdig : Nat.digits 2 (2 * m + 1) = 1 :: Nat.digits 2 m := by
    rw [Nat.digits_def' (by decide : 1 < 2) h2m]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]
  have hle : tm m ≤ 1 := tm_le m
  dsimp [tm] at hle ⊢
  rw [hdig, List.count_cons]
  simp
  omega

private lemma tm_no_111 (i : ℕ) : ¬ (tm i = 1 ∧ tm (i + 1) = 1 ∧ tm (i + 2) = 1) := by
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have h1 := tm_even m
    have h2 := tm_odd m
    have hle := tm_le m
    omega
  · have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    have h2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    have h3 := tm_even (m + 1)
    have h4 := tm_odd (m + 1)
    have hle := tm_le (m + 1)
    rw [h1, h2]
    omega

private lemma tm_no_000 (i : ℕ) : ¬ (tm i = 0 ∧ tm (i + 1) = 0 ∧ tm (i + 2) = 0) := by
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · have h1 := tm_even m
    have h2 := tm_odd m
    have hle := tm_le m
    omega
  · have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    have h2 : 2 * m + 1 + 2 = 2 * (m + 1) + 1 := by ring
    have h3 := tm_even (m + 1)
    have h4 := tm_odd (m + 1)
    have hle := tm_le (m + 1)
    rw [h1, h2]
    omega

private def is1100 (j : ℕ) : Prop :=
  tm j = 1 ∧ tm (j + 1) = 1 ∧ tm (j + 2) = 0 ∧ tm (j + 3) = 0

private instance : DecidablePred is1100 := fun j =>
  inferInstanceAs (Decidable (tm j = 1 ∧ tm (j + 1) = 1 ∧ tm (j + 2) = 0 ∧ tm (j + 3) = 0))

private def is010 (j : ℕ) : Prop :=
  tm j = 0 ∧ tm (j + 1) = 1 ∧ tm (j + 2) = 0

private instance : DecidablePred is010 := fun j =>
  inferInstanceAs (Decidable (tm j = 0 ∧ tm (j + 1) = 1 ∧ tm (j + 2) = 0))

private lemma is1100_even_false (m : ℕ) : ¬ is1100 (2 * m) := by
  intro ⟨h0, h1, _, _⟩
  have he := tm_even m
  have ho := tm_odd m
  have hle := tm_le m
  omega

private lemma is1100_odd_iff (m : ℕ) : is1100 (2 * m + 1) ↔ is010 m := by
  dsimp [is1100, is010]
  have h0 := tm_odd m
  have h1 : tm (2 * m + 1 + 1) = tm (m + 1) := by
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, tm_even]
  have h2 : tm (2 * m + 1 + 2) = 1 - tm (m + 1) := by
    rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, tm_odd]
  have h3 : tm (2 * m + 1 + 3) = tm (m + 2) := by
    rw [show 2 * m + 1 + 3 = 2 * (m + 2) by ring, tm_even]
  have hle0 := tm_le m
  have hle1 := tm_le (m + 1)
  rw [h0, h1, h2, h3]
  omega

private lemma tm_no_dbl_1100 (i : ℕ) : ¬ (is1100 i ∧ is1100 (i + 4)) := by
  rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
  · intro ⟨h, _⟩
    exact is1100_even_false m h
  · rw [show 2 * m + 1 + 4 = 2 * (m + 2) + 1 by ring, is1100_odd_iff, is1100_odd_iff]
    rintro ⟨⟨hm0, hm1, hm2⟩, ⟨_, hm3, hm4⟩⟩
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · apply tm_no_000 q
      rw [tm_even] at hm0
      rw [show 2 * q + 2 = 2 * (q + 1) by ring, tm_even] at hm2
      rw [show 2 * q + 2 + 2 = 2 * (q + 2) by ring, tm_even] at hm4
      exact ⟨hm0, hm2, hm4⟩
    · apply tm_no_111 q
      rw [tm_odd] at hm0
      rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring, tm_even] at hm1
      rw [show 2 * q + 1 + 2 + 2 = 2 * (q + 2) + 1 by ring, tm_odd] at hm4
      have hle0 := tm_le q
      have hle2 := tm_le (q + 2)
      omega

private lemma pos_succ (k : ℕ) :
    pos (k + 1) = if is1100 (pos k) then pos k + 4 else pos k + 1 := rfl

private lemma w_eq (k : ℕ) :
    w k = if is1100 (pos k) then 1 else tm (pos k) := rfl

private lemma w_le (k : ℕ) : w k ≤ 1 := by
  rw [w_eq]
  split_ifs
  · exact le_rfl
  · exact tm_le _

private lemma no_four_ones (k : ℕ) :
    w k = 0 ∨ w (k + 1) = 0 ∨ w (k + 2) = 0 ∨ w (k + 3) = 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hw0, hw1, hw2, hw3⟩
  have hle0 := w_le k
  have hle1 := w_le (k + 1)
  have hle2 := w_le (k + 2)
  have hle3 := w_le (k + 3)
  have hw0' : w k = 1 := by omega
  have hw1' : w (k + 1) = 1 := by omega
  have hw2' : w (k + 2) = 1 := by omega
  have hw3' : w (k + 3) = 1 := by omega
  set p := pos k
  by_cases h0 : is1100 p
  · have hp1 : pos (k + 1) = p + 4 := by rw [pos_succ, if_pos h0]
    by_cases h1 : is1100 (p + 4)
    · exact tm_no_dbl_1100 p ⟨h0, h1⟩
    · have ht4 : tm (p + 4) = 1 := by
        have := hw1'
        rwa [w_eq, hp1, if_neg h1] at this
      have hp2 : pos (k + 2) = p + 5 := by
        rw [pos_succ, hp1, if_neg h1]
      by_cases h2 : is1100 (p + 5)
      · exact tm_no_111 (p + 4) ⟨ht4, h2.1, h2.2.1⟩
      · have ht5 : tm (p + 5) = 1 := by
          have := hw2'
          rwa [w_eq, hp2, if_neg h2] at this
        have hp3 : pos (k + 3) = p + 6 := by
          rw [pos_succ, hp2, if_neg h2]
        by_cases h3 : is1100 (p + 6)
        · exact tm_no_111 (p + 4) ⟨ht4, ht5, h3.1⟩
        · have ht6 : tm (p + 6) = 1 := by
            have := hw3'
            rwa [w_eq, hp3, if_neg h3] at this
          exact tm_no_111 (p + 4) ⟨ht4, ht5, ht6⟩
  · have ht0 : tm p = 1 := by
      have := hw0'
      rwa [w_eq, if_neg h0] at this
    have hp1 : pos (k + 1) = p + 1 := by rw [pos_succ, if_neg h0]
    by_cases h1 : is1100 (p + 1)
    · exact tm_no_111 p ⟨ht0, h1.1, h1.2.1⟩
    · have ht1 : tm (p + 1) = 1 := by
        have := hw1'
        rwa [w_eq, hp1, if_neg h1] at this
      have hp2 : pos (k + 2) = p + 2 := by
        rw [pos_succ, hp1, if_neg h1]
      by_cases h2 : is1100 (p + 2)
      · exact tm_no_111 p ⟨ht0, ht1, h2.1⟩
      · have ht2 : tm (p + 2) = 1 := by
          have := hw2'
          rwa [w_eq, hp2, if_neg h2] at this
        exact tm_no_111 p ⟨ht0, ht1, ht2⟩

private def ch (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if tm j ≠ tm (j + 1) then 1 else 0

private lemma ch_succ (n : ℕ) :
    ch (n + 1) = ch n + if tm n ≠ tm (n + 1) then 1 else 0 := by
  dsimp [ch]
  rw [Finset.sum_range_succ]

private lemma ch_two_mul_add (m : ℕ) : ch (2 * m) + ch m = 2 * m := by
  induction m with
  | zero => simp [ch]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, ch_succ, ch_succ, ch_succ m]
    have h0 := tm_even m
    have h1 := tm_odd m
    have h2 : tm (2 * m + 1 + 1) = tm (m + 1) := by
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, tm_even]
    have hle0 := tm_le m
    have hle1 := tm_le (m + 1)
    rw [h0, h1, h2]
    split_ifs <;> omega

private def E (n : ℕ) : ℤ := 3 * (ch n : ℤ) - 2 * (n : ℤ)

private lemma E_even (m : ℕ) : E (2 * m) = - E m := by
  have h := ch_two_mul_add m
  dsimp [E]
  omega

private lemma E_odd (m : ℕ) : E (2 * m + 1) = - E m + 1 := by
  have h := ch_two_mul_add m
  have hc : ch (2 * m + 1) = ch (2 * m) + 1 := by
    rw [ch_succ]
    have h0 := tm_even m
    have h1 := tm_odd m
    have hle := tm_le m
    split_ifs <;> omega
  dsimp [E]
  omega

private lemma E_bound (n : ℕ) : |E n| ≤ (Nat.log 2 n : ℤ) + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases eq_or_ne m 0 with rfl | hm
      · simp [E, ch]
      · have hlt : m < 2 * m := by omega
        have hih := ih m hlt
        have hlog : Nat.log 2 m ≤ Nat.log 2 (2 * m) := Nat.log_mono_right (by omega)
        rw [E_even, abs_neg]
        omega
    · rcases eq_or_ne m 0 with rfl | hm
      · have h1 : tm 1 = 1 := by simpa [tm_zero] using tm_odd 0
        simp [E, ch, tm_zero, h1]
      · have hlt : m < 2 * m + 1 := by omega
        have hih := ih m hlt
        have hpow : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m + 1 := by
          have hp := Nat.pow_log_le_self 2 hm
          rw [pow_succ']
          omega
        have hlog : Nat.log 2 m + 1 ≤ Nat.log 2 (2 * m + 1) :=
          Nat.le_log_of_pow_le (by decide : 1 < 2) hpow
        rw [E_odd]
        have habs : |- E m + 1| ≤ |E m| + 1 := by
          have := abs_add_le (- E m) 1
          simpa using this
        omega

private def zc (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if tm j = 0 then 1 else 0

private lemma zc_succ (n : ℕ) :
    zc (n + 1) = zc n + if tm n = 0 then 1 else 0 := by
  dsimp [zc]
  rw [Finset.sum_range_succ]

private lemma zc_two_mul (m : ℕ) : zc (2 * m) = m := by
  induction m with
  | zero => simp [zc]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, zc_succ, zc_succ, ih]
    have h0 := tm_even m
    have h1 := tm_odd m
    have hle := tm_le m
    split_ifs <;> omega

private lemma zc_bound (p : ℕ) : |2 * (zc p : ℤ) - (p : ℤ)| ≤ 1 := by
  rcases Nat.even_or_odd' p with ⟨m, rfl | rfl⟩
  · rw [zc_two_mul, abs_le]
    constructor <;> omega
  · rw [zc_succ, zc_two_mul, abs_le]
    split_ifs <;> constructor <;> omega

private def c010 (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, if is010 j then 1 else 0

private lemma c010_succ (m : ℕ) :
    c010 (m + 1) = c010 m + if is010 m then 1 else 0 := by
  dsimp [c010]
  rw [Finset.sum_range_succ]

private def c1100 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if is1100 j then 1 else 0

private lemma c1100_succ (n : ℕ) :
    c1100 (n + 1) = c1100 n + if is1100 n then 1 else 0 := by
  dsimp [c1100]
  rw [Finset.sum_range_succ]

private lemma c1100_mono {a b : ℕ} (hab : a ≤ b) : c1100 a ≤ c1100 b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [c1100_succ]
    omega

private lemma c1100_le_add (a d : ℕ) : c1100 (a + d) ≤ c1100 a + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = (a + d) + 1 by ring, c1100_succ]
    split_ifs <;> omega

private lemma c1100_two_mul (m : ℕ) : c1100 (2 * m) = c010 m := by
  induction m with
  | zero => simp [c1100, c010]
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, c1100_succ, c1100_succ, ih, c010_succ]
    have h0 : ¬ is1100 (2 * m) := is1100_even_false m
    have h1 : is1100 (2 * m + 1) ↔ is010 m := is1100_odd_iff m
    simp [h0, h1]

private lemma c010_two_mul_add_ch (q : ℕ) : c010 (2 * q) + ch q = q := by
  induction q with
  | zero => simp [c010, ch]
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, c010_succ, c010_succ, ch_succ]
    have he : is010 (2 * q) ↔ tm q = 0 ∧ tm (q + 1) = 0 := by
      dsimp [is010]
      have h0 := tm_even q
      have h1 := tm_odd q
      have h2 : tm (2 * q + 2) = tm (q + 1) := by
        rw [show 2 * q + 2 = 2 * (q + 1) by ring, tm_even]
      have hle0 := tm_le q
      have hle1 := tm_le (q + 1)
      rw [h0, h1, h2]
      omega
    have ho : is010 (2 * q + 1) ↔ tm q = 1 ∧ tm (q + 1) = 1 := by
      dsimp [is010]
      have h0 := tm_odd q
      have h1 : tm (2 * q + 1 + 1) = tm (q + 1) := by
        rw [show 2 * q + 1 + 1 = 2 * (q + 1) by ring, tm_even]
      have h2 : tm (2 * q + 1 + 2) = 1 - tm (q + 1) := by
        rw [show 2 * q + 1 + 2 = 2 * (q + 1) + 1 by ring, tm_odd]
      have hle0 := tm_le q
      have hle1 := tm_le (q + 1)
      rw [h0, h1, h2]
      omega
    simp only [he, ho]
    have hle0 := tm_le q
    have hle1 := tm_le (q + 1)
    split_ifs <;> omega

private lemma c1100_four_mul (q : ℕ) : c1100 (4 * q) + ch q = q := by
  rw [show 4 * q = 2 * (2 * q) by ring, c1100_two_mul, c010_two_mul_add_ch]

private lemma c1100_bound (p : ℕ) :
    |12 * (c1100 p : ℤ) - (p : ℤ)| ≤ 4 * (Nat.log 2 p : ℤ) + 43 := by
  set q := p / 4
  set r := p % 4
  have hp : p = 4 * q + r := by omega
  have hr : r ≤ 3 := by omega
  have hlo : c1100 (4 * q) ≤ c1100 p := c1100_mono (by omega)
  have hhi : c1100 p ≤ c1100 (4 * q) + r := by
    conv_lhs => rw [hp]
    exact c1100_le_add (4 * q) r
  have h4q := c1100_four_mul q
  have hE := E_bound q
  have ⟨hE1, hE2⟩ := abs_le.mp hE
  have hlog : Nat.log 2 q ≤ Nat.log 2 p := Nat.log_mono_right (by omega)
  have hlogZ : (Nat.log 2 q : ℤ) ≤ (Nat.log 2 p : ℤ) := by exact_mod_cast hlog
  have hid : 12 * (c1100 p : ℤ) - (p : ℤ) =
      12 * ((c1100 p : ℤ) - (c1100 (4 * q) : ℤ)) - 4 * E q - (r : ℤ) := by
    dsimp [E]
    omega
  rw [hid, abs_le]
  constructor <;> omega

private def Z (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, if w j = 0 then 1 else 0

private lemma Z_succ (k : ℕ) :
    Z (k + 1) = Z k + if w k = 0 then 1 else 0 := by
  dsimp [Z]
  rw [Finset.sum_range_succ]

private lemma inv (k : ℕ) :
    k + 3 * c1100 (pos k) = pos k ∧ Z k + 2 * c1100 (pos k) = zc (pos k) := by
  induction k with
  | zero =>
    simp [pos, c1100, Z, zc]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    set p := pos k
    by_cases hp : is1100 p
    · have hp' : pos (k + 1) = p + 4 := by rw [pos_succ, if_pos hp]
      have hw : w k = 1 := by rw [w_eq, if_pos hp]
      have hZ : Z (k + 1) = Z k := by rw [Z_succ, hw]; simp
      have hc : c1100 (p + 4) = c1100 p + 1 := by
        rw [show p + 4 = p + 1 + 1 + 1 + 1 by ring,
          c1100_succ, c1100_succ, c1100_succ, c1100_succ]
        have hp1 : ¬ is1100 (p + 1) := by
          intro h
          have : tm (p + 2) = 1 := h.2.1
          have : tm (p + 2) = 0 := hp.2.2.1
          omega
        have hp2 : ¬ is1100 (p + 2) := by
          intro h
          have : tm (p + 2) = 1 := h.1
          have : tm (p + 2) = 0 := hp.2.2.1
          omega
        have hp3 : ¬ is1100 (p + 3) := by
          intro h
          have : tm (p + 3) = 1 := h.1
          have : tm (p + 3) = 0 := hp.2.2.2
          omega
        simp [hp, hp1, hp2, hp3]
      have hzc : zc (p + 4) = zc p + 2 := by
        rw [show p + 4 = p + 1 + 1 + 1 + 1 by ring,
          zc_succ, zc_succ, zc_succ, zc_succ]
        rcases hp with ⟨ht0, ht1, ht2, ht3⟩
        simp [ht0, ht1, ht2, ht3]
      rw [hp', hc, hZ, hzc]
      omega
    · have hp' : pos (k + 1) = p + 1 := by rw [pos_succ, if_neg hp]
      have hw : w k = tm p := by rw [w_eq, if_neg hp]
      rw [hp', c1100_succ, Z_succ, zc_succ, hw]
      simp only [hp, ↓reduceIte]
      omega

private lemma pos_le (k : ℕ) : pos k ≤ 4 * k := by
  induction k with
  | zero => simp [pos]
  | succ k ih =>
    rw [pos_succ]
    split_ifs <;> omega

private lemma Z_diff_bound (k : ℕ) :
    |18 * (Z k : ℤ) - 8 * (k : ℤ)| ≤ 4 * (Nat.log 2 (pos k) : ℤ) + 52 := by
  have ⟨h1, h2⟩ := inv k
  have ⟨hz1, hz2⟩ := abs_le.mp (zc_bound (pos k))
  have ⟨hc1, hc2⟩ := abs_le.mp (c1100_bound (pos k))
  have hid : 18 * (Z k : ℤ) - 8 * (k : ℤ) =
      9 * (2 * (zc (pos k) : ℤ) - (pos k : ℤ)) - (12 * (c1100 (pos k) : ℤ) - (pos k : ℤ)) := by
    omega
  rw [hid, abs_le]
  constructor <;> omega

private lemma lt_two_pow (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma log_4k_le (k : ℕ) : Nat.log 2 (4 * k) ≤ k + 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hk0 : 4 * k ≠ 0 := by omega
    have hpow : 2 ^ Nat.log 2 (4 * k) ≤ 4 * k := Nat.pow_log_le_self 2 hk0
    have hlt : 4 * k < 2 ^ (k + 2) := by
      have hk2 := lt_two_pow k
      rw [show k + 2 = 2 + k by ring, pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
      omega
    have hltpow : 2 ^ Nat.log 2 (4 * k) < 2 ^ (k + 2) := lt_of_le_of_lt hpow hlt
    have hlog : Nat.log 2 (4 * k) < k + 2 :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hltpow
    omega

private lemma Z_ge_linear (k : ℕ) : 4 * k ≤ 18 * Z k + 56 := by
  have ⟨hd1, hd2⟩ := abs_le.mp (Z_diff_bound k)
  have hlog1 : Nat.log 2 (pos k) ≤ Nat.log 2 (4 * k) := Nat.log_mono_right (pos_le k)
  have hlog2 := log_4k_le k
  have hlogZ : (Nat.log 2 (pos k) : ℤ) ≤ (k : ℤ) + 1 := by exact_mod_cast le_trans hlog1 hlog2
  omega

private lemma Z_le_self (k : ℕ) : Z k ≤ k := by
  induction k with
  | zero => simp [Z]
  | succ k ih =>
    rw [Z_succ]
    split_ifs <;> omega

private lemma Z_mono {a b : ℕ} (hab : a ≤ b) : Z a ≤ Z b := by
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    rw [Z_succ]
    omega

private lemma zeros_infinite : Set.Infinite {k : ℕ | w k = 0} := by
  apply Set.infinite_of_forall_exists_gt
  intro m
  by_contra h
  push Not at h
  have hconst : ∀ t : ℕ, Z (m + 1 + t) = Z (m + 1) := by
    intro t
    induction t with
    | zero => rfl
    | succ t iht =>
      rw [show m + 1 + (t + 1) = (m + 1 + t) + 1 by ring, Z_succ, iht]
      have hne : w (m + 1 + t) ≠ 0 := fun hw => absurd (h (m + 1 + t) hw) (by omega)
      simp [hne]
  set k := 5 * m + 25
  have hZ : Z k ≤ m + 1 := by
    rw [show k = m + 1 + (4 * m + 24) by ring, hconst]
    exact Z_le_self (m + 1)
  have hlin := Z_ge_linear k
  omega

private lemma Z_eq_count (k : ℕ) : Z k = Nat.count (fun j => w j = 0) k := by
  induction k with
  | zero => simp [Z]
  | succ k ih =>
    rw [Z_succ, Nat.count_succ, ih]

private lemma count_nth_eq (m : ℕ) :
    Nat.count (fun j => w j = 0) (Nat.nth (fun j => w j = 0) m) = m :=
  Nat.count_nth_of_infinite zeros_infinite m

private lemma Z_nth_eq (m : ℕ) : Z (Nat.nth (fun j => w j = 0) m) = m := by
  rw [Z_eq_count, count_nth_eq]

private lemma gap_one_to_four (n : ℕ) (hn : 2 ≤ n) :
    a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3 ∨ a n - a (n - 1) = 4 := by
  set m := n - 2
  have hn1 : n - 1 = m + 1 := by omega
  have hnm : n - 1 - 1 = m := by omega
  set k1 := Nat.nth (fun k => w k = 0) m
  set k2 := Nat.nth (fun k => w k = 0) (m + 1)
  have ha1 : a (n - 1) = k1 + 1 := by dsimp [a]; rw [hnm]
  have ha2 : a n = k2 + 1 := by dsimp [a]; rw [hn1]
  have hlt : k1 < k2 := Nat.nth_strictMono zeros_infinite (Nat.lt_succ_self m)
  have hk1_mem : w k1 = 0 := Nat.nth_mem_of_infinite zeros_infinite m
  have hcnt_k1 : Nat.count (fun k => w k = 0) (k1 + 1) = m + 1 := by
    rw [Nat.count_succ, if_pos hk1_mem, count_nth_eq]
  have hle_of_mem : ∀ j, k1 + 1 ≤ j → w j = 0 → k2 ≤ j := by
    intro j hj1 hjw
    have hcnt : m + 1 ≤ Nat.count (fun k => w k = 0) j := by
      rw [← hcnt_k1, ← Z_eq_count, ← Z_eq_count]
      exact Z_mono hj1
    have hnth : Nat.nth (fun k => w k = 0) (Nat.count (fun k => w k = 0) j) = j :=
      Nat.nth_count hjw
    rw [← hnth]
    exact (Nat.nth_strictMono zeros_infinite).monotone hcnt
  have hle4 : k2 ≤ k1 + 4 := by
    rcases no_four_ones (k1 + 1) with h0 | h1 | h2 | h3
    · exact le_trans (hle_of_mem (k1 + 1) le_rfl h0) (by omega)
    · exact le_trans (hle_of_mem (k1 + 1 + 1) (by omega) h1) (by omega)
    · exact le_trans (hle_of_mem (k1 + 1 + 2) (by omega) h2) (by omega)
    · exact le_trans (hle_of_mem (k1 + 1 + 3) (by omega) h3) (by omega)
  rw [ha1, ha2]
  omega

private lemma sq_le_four_mul_pow (m : ℕ) : m ^ 2 ≤ 4 * 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases lt_or_ge m 4 with hm | hm
    · interval_cases m <;> decide
    · calc
        (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
        _ ≤ 2 * (4 * 2 ^ m) := by omega
        _ = 4 * 2 ^ (m + 1) := by ring

private lemma tendsto_log_bound_div :
    Tendsto (fun n : ℕ => (Nat.log 2 (20 * n + 56) : ℝ) / n) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun n => (Nat.log 2 (20 * n + 56) : ℝ) / n
  let h : ℕ → ℝ := fun n => (80 : ℝ) / n + 224 / (n : ℝ) ^ 2
  have hh : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (80 : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => (224 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa [h] using h1.add h2
  have hg2 : Tendsto (fun n => (g n) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg (g n)) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    set m := Nat.log 2 (20 * n + 56)
    have hm2 : (m : ℝ) ^ 2 ≤ 4 * (20 * (n : ℝ) + 56) := by
      have hsq : m ^ 2 ≤ 4 * 2 ^ m := sq_le_four_mul_pow m
      have hpow : 2 ^ m ≤ 20 * n + 56 := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast le_trans hsq (by omega)
    dsimp [g, h]
    rw [div_pow, div_le_iff₀ (pow_pos hnR 2)]
    calc
      (m : ℝ) ^ 2 ≤ 80 * (n : ℝ) + 224 := by linarith
      _ = (80 / (n : ℝ) + 224 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by
        field_simp [hnR.ne']
  have hsqrt : Tendsto (fun n => Real.sqrt ((g n) ^ 2)) atTop (𝓝 0) := by
    have h0 : Real.sqrt 0 = 0 := Real.sqrt_zero
    rw [← h0]
    exact Real.continuous_sqrt.continuousAt.tendsto.comp hg2
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  exact Real.sqrt_sq (by positivity)

private lemma a_bound (n : ℕ) (hn : 1 ≤ n) :
    |8 * (a n : ℤ) - 18 * (n : ℤ)| ≤ 4 * (Nat.log 2 (20 * n + 56) : ℤ) + 62 := by
  set k := Nat.nth (fun j => w j = 0) (n - 1)
  have ha : a n = k + 1 := rfl
  have hkZ : Z k = n - 1 := Z_nth_eq (n - 1)
  have hZ : (Z k : ℤ) = (n : ℤ) - 1 := by omega
  have hlin : 4 * k ≤ 20 * n + 56 := by
    have := Z_ge_linear k
    omega
  have ⟨hd1, hd2⟩ := abs_le.mp (Z_diff_bound k)
  have hlog : Nat.log 2 (pos k) ≤ Nat.log 2 (20 * n + 56) :=
    Nat.log_mono_right (le_trans (pos_le k) hlin)
  have hlogZ : (Nat.log 2 (pos k) : ℤ) ≤ (Nat.log 2 (20 * n + 56) : ℤ) := by exact_mod_cast hlog
  rw [ha, abs_le]
  constructor <;> omega

private lemma limit_nine_fourths :
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 4)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) * ((Nat.log 2 (20 * n + 56) : ℝ) / n))
      atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ) / 2)).mul tendsto_log_bound_div
    rw [mul_zero] at ht
    exact ht
  have h2 : Tendsto (fun n : ℕ => ((62 : ℝ) / 8) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hrhs : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) * ((Nat.log 2 (20 * n + 56) : ℝ) / n) +
      ((62 : ℝ) / 8) / (n : ℝ)) atTop (𝓝 0) := by
    have ht := h1.add h2
    rw [add_zero] at ht
    exact ht
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hrhs
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h8n : (0 : ℝ) < 8 * (n : ℝ) := mul_pos (by norm_num) hnR
  have hdiffR : |8 * (a n : ℝ) - 18 * (n : ℝ)| ≤ 4 * (Nat.log 2 (20 * n + 56) : ℝ) + 62 := by
    exact_mod_cast a_bound n hn
  rw [Real.norm_eq_abs, show (a n : ℝ) / n - 9 / 4 =
      (8 * (a n : ℝ) - 18 * (n : ℝ)) / (8 * (n : ℝ)) by field_simp [hnR.ne']; ring,
    abs_div, abs_of_pos h8n]
  calc
    |8 * (a n : ℝ) - 18 * (n : ℝ)| / (8 * (n : ℝ))
        ≤ (4 * (Nat.log 2 (20 * n + 56) : ℝ) + 62) / (8 * (n : ℝ)) :=
      div_le_div_of_nonneg_right hdiffR h8n.le
    _ = ((1 : ℝ) / 2) * ((Nat.log 2 (20 * n + 56) : ℝ) / n) + ((62 : ℝ) / 8) / (n : ℝ) := by
      ring

theorem main_proved :
    (∀ n : ℕ, 2 ≤ n →
      a n - a (n - 1) = 1 ∨ a n - a (n - 1) = 2 ∨ a n - a (n - 1) = 3 ∨ a n - a (n - 1) = 4) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 (9 / 4)) :=
  ⟨gap_one_to_four, limit_nine_fourths⟩

end OMA.S_oeis_a285091

theorem OMA.solution : type_of% @OMA.S_oeis_a285091.main :=
  OMA.S_oeis_a285091.main_proved
