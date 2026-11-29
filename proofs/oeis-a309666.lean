import OMAStatements.S_oeis_a309666

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a309666
open PowerSeries
open scoped PowerSeries

private noncomputable def fracRoot (m : ℕ) : ℝ := Real.sqrt m - (m.sqrt : ℝ)
private noncomputable def digit (x : ℝ) : ℤ := ⌊x⁻¹⌋
private noncomputable def shift (x : ℝ) : ℝ := Int.fract x⁻¹
private noncomputable def digitAt (x : ℝ) (j : ℕ) : ℤ := digit (shift^[j] x)

private noncomputable def den (x : ℝ) : ℕ → ℤ
  | 0 => 1
  | 1 => digitAt x 0
  | i + 2 => digitAt x (i + 1) * den x (i + 1) + den x i

private def hasDenominators (n : ℕ) (x : ℝ) : Prop :=
  ∀ i < n, den x i = Nat.fib (i + 1)

private def eligible (n m : ℕ) : Prop :=
  ¬ IsSquare m ∧ hasDenominators n (fracRoot m)

private noncomputable def sequence (n : ℕ) : ℕ :=
  if n = 0 then 0 else sInf {m : ℕ | eligible n m}

private def selected (p q : ℕ) : ℕ × ℕ :=
  if q % 2 = 1 then (p, q) else (q, p + q)

private def radicand (z : ℕ × ℕ) : ℕ :=
  ((z.2 + 1) / 2) ^ 2 + z.1 + 1

private def candidate (k : ℕ) : ℕ :=
  radicand (selected (Nat.fib k) (Nat.fib (k + 1)))

private lemma int_fract_sqrt (m : ℕ) : Int.fract (Real.sqrt m) = fracRoot m := by
  have hle : (m.sqrt : ℝ) ≤ Real.sqrt m := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast (show m.sqrt ^ 2 ≤ m by simpa [sq] using Nat.sqrt_le m)
  have hlt : Real.sqrt m < (m.sqrt : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have : (m : ℝ) < ((m.sqrt + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (show m < (m.sqrt + 1) ^ 2 by simpa [sq] using Nat.lt_succ_sqrt m)
    push_cast at this
    exact this
  have hfl : ⌊Real.sqrt m⌋ = (m.sqrt : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hle, by push_cast; linarith⟩
  unfold Int.fract fracRoot
  rw [hfl]
  push_cast
  rfl

private lemma r_succ_eq (m j : ℕ) : r m (j + 1) = (shift^[j] (fracRoot m))⁻¹ := by
  induction j with
  | zero =>
    simp [r, int_fract_sqrt]
  | succ j ih =>
    rw [r, ih, Function.iterate_succ_apply', shift]

private lemma c_succ_eq (m j : ℕ) : c m (j + 1) = digitAt (fracRoot m) j := by
  simp only [c, r_succ_eq, digitAt, digit]

private lemma q_eq_den (m i : ℕ) : q m i = den (fracRoot m) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => rfl
    | 1 => simp [q, den, c_succ_eq]
    | t + 2 =>
      simp only [q, den, c_succ_eq, ih (t + 1) (by omega), ih t (by omega)]

private lemma a_eq_sequence {n : ℕ} (hn : 1 ≤ n) : a n = sequence n := by
  have hn0 : n ≠ 0 := by omega
  simp only [a, sequence, hn0, ↓reduceIte]
  congr 1
  ext m
  simp only [eligible, hasDenominators, q_eq_den]

private lemma fib_mono_succ (n : ℕ) : Nat.fib n ≤ Nat.fib (n + 1) := by
  cases n with
  | zero => decide
  | succ k => rw [Nat.fib_add_two]; omega

private lemma fib_add_two_le_two_mul (n : ℕ) : Nat.fib (n + 2) ≤ 2 * Nat.fib (n + 1) := by
  rw [Nat.fib_add_two]
  have := fib_mono_succ n
  omega

private lemma cassini (k : ℕ) :
    (Nat.fib (k + 1) : ℤ) ^ 2 - (Nat.fib k : ℤ) * (Nat.fib (k + 2) : ℤ) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => norm_num [Nat.fib]
  | succ k ih =>
    have h1 : (Nat.fib (k + 2) : ℤ) = Nat.fib k + Nat.fib (k + 1) := by
      exact_mod_cast Nat.fib_add_two
    have h2 : (Nat.fib (k + 3) : ℤ) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      exact_mod_cast Nat.fib_add_two
    have hpow : (-1 : ℤ) ^ (k + 1) = -((-1 : ℤ) ^ k) := by rw [pow_succ]; ring
    rw [show k + 1 + 1 = k + 2 from rfl, show k + 1 + 2 = k + 3 from rfl, hpow]
    nlinarith

private lemma fib_mod_two_add_three (n : ℕ) : Nat.fib (n + 3) % 2 = Nat.fib n % 2 := by
  have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  omega

private lemma fib_not_both_even (n : ℕ) : Nat.fib n % 2 = 1 ∨ Nat.fib (n + 1) % 2 = 1 := by
  induction n with
  | zero => right; decide
  | succ n ih =>
    have h : Nat.fib (n + 1 + 1) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
    rcases ih with h0 | h1
    · by_cases h2 : Nat.fib (n + 1) % 2 = 1
      · left; exact h2
      · right; omega
    · left; exact h1

private lemma hasDenominators_succ_iff (k : ℕ) (x : ℝ) :
    hasDenominators (k + 1) x ↔ ∀ j < k, digitAt x j = 1 := by
  constructor
  · intro h j hj
    cases j with
    | zero =>
      have h1 := h 1 (by omega)
      simpa [den, Nat.fib] using h1
    | succ t =>
      have h0 := h t (by omega)
      have h1 := h (t + 1) (by omega)
      have h2 := h (t + 2) (by omega)
      simp only [den] at h2
      rw [h1, h0] at h2
      have hfib : (Nat.fib (t + 3) : ℤ) = Nat.fib (t + 1) + Nat.fib (t + 2) := by
        exact_mod_cast Nat.fib_add_two
      have hpos : (0 : ℤ) < Nat.fib (t + 2) := by
        exact_mod_cast Nat.fib_pos.mpr (by omega)
      nlinarith
  · intro h i hi
    induction i using Nat.strong_induction_on with
    | h i ih =>
      match i with
      | 0 => simp [den, Nat.fib]
      | 1 =>
        have hd := h 0 (by omega)
        simp [den, hd, Nat.fib]
      | t + 2 =>
        have hd := h (t + 1) (by omega)
        have ht1 := ih (t + 1) (by omega) (by omega)
        have ht0 := ih t (by omega) (by omega)
        have hfib : (Nat.fib (t + 3) : ℤ) = Nat.fib (t + 1) + Nat.fib (t + 2) := by
          exact_mod_cast Nat.fib_add_two
        simp only [den]
        rw [hd, ht1, ht0, hfib]
        ring

private lemma digit_eq_one_iff {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    digit x = 1 ↔ (1 : ℝ) / 2 < x := by
  unfold digit
  rw [Int.floor_eq_iff]
  push_cast
  have hge : (1 : ℝ) ≤ x⁻¹ := by
    rw [one_le_inv₀ hx0]
    exact le_of_lt hx1
  constructor
  · intro ⟨_, hlt⟩
    have h2 : (1 : ℝ) < (1 + 1) * x := by
      have := mul_lt_mul_of_pos_right hlt hx0
      rwa [inv_mul_cancel₀ (ne_of_gt hx0)] at this
    linarith
  · intro hhalf
    refine ⟨hge, ?_⟩
    have hlt2 : x⁻¹ < 2 := by
      rw [inv_lt_comm₀ hx0 (by norm_num : (0 : ℝ) < 2)]
      linarith
    linarith

private lemma shift_of_digit_eq_one {x : ℝ} (h : digit x = 1) : shift x = x⁻¹ - 1 := by
  unfold shift Int.fract
  have hfl : ⌊x⁻¹⌋ = 1 := h
  rw [hfl]
  norm_num

private lemma between_inv_sub_one {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    min a b < x ∧ x < max a b ↔
      min (a⁻¹ - 1) (b⁻¹ - 1) < x⁻¹ - 1 ∧ x⁻¹ - 1 < max (a⁻¹ - 1) (b⁻¹ - 1) := by
  rcases le_total a b with hab | hba
  · have hinv : b⁻¹ - 1 ≤ a⁻¹ - 1 := by
      have := inv_anti₀ ha hab
      linarith
    rw [min_eq_left hab, max_eq_right hab, min_eq_right hinv, max_eq_left hinv]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨by have := inv_strictAnti₀ hx h2; linarith,
             by have := inv_strictAnti₀ ha h1; linarith⟩
    · intro ⟨h1, h2⟩
      have h1' : b⁻¹ < x⁻¹ := by linarith
      have h2' : x⁻¹ < a⁻¹ := by linarith
      exact ⟨(inv_lt_inv₀ hx ha).mp h2', (inv_lt_inv₀ hb hx).mp h1'⟩
  · have hinv : a⁻¹ - 1 ≤ b⁻¹ - 1 := by
      have := inv_anti₀ hb hba
      linarith
    rw [min_eq_right hba, max_eq_left hba, min_eq_left hinv, max_eq_right hinv]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨by have := inv_strictAnti₀ hx h2; linarith,
             by have := inv_strictAnti₀ hb h1; linarith⟩
    · intro ⟨h1, h2⟩
      have h1' : a⁻¹ < x⁻¹ := by linarith
      have h2' : x⁻¹ < b⁻¹ := by linarith
      exact ⟨(inv_lt_inv₀ hx hb).mp h2', (inv_lt_inv₀ ha hx).mp h1'⟩

private lemma fib_ratio_inv_sub_one (j : ℕ) :
    ((Nat.fib (j + 1) : ℝ) / Nat.fib (j + 2))⁻¹ - 1 = (Nat.fib j : ℝ) / Nat.fib (j + 1) := by
  have hpos1 : (0 : ℝ) < Nat.fib (j + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hpos2 : (0 : ℝ) < Nat.fib (j + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hfib : (Nat.fib (j + 2) : ℝ) = Nat.fib j + Nat.fib (j + 1) := by
    exact_mod_cast Nat.fib_add_two
  rw [inv_div]
  field_simp [ne_of_gt hpos1, ne_of_gt hpos2]
  linarith

private lemma half_le_fib_ratio (j : ℕ) :
    (1 : ℝ) / 2 ≤ (Nat.fib (j + 1) : ℝ) / Nat.fib (j + 2) := by
  have hpos2 : (0 : ℝ) < Nat.fib (j + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hle : (Nat.fib (j + 2) : ℝ) ≤ 2 * Nat.fib (j + 1) := by
    exact_mod_cast fib_add_two_le_two_mul j
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hpos2]
  linarith

private lemma all_digits_one_iff (k : ℕ) :
    ∀ x : ℝ, 0 < x → x < 1 → (∀ j, x ≠ (Nat.fib j : ℝ) / Nat.fib (j + 1)) →
      ((∀ j < k, digitAt x j = 1) ↔
        min ((Nat.fib k : ℝ) / Nat.fib (k + 1)) ((Nat.fib (k + 1) : ℝ) / Nat.fib (k + 2)) < x ∧
        x < max ((Nat.fib k : ℝ) / Nat.fib (k + 1)) ((Nat.fib (k + 1) : ℝ) / Nat.fib (k + 2))) := by
  induction k with
  | zero =>
    intro x hx0 hx1 _
    simp [Nat.fib, hx0, hx1]
  | succ k ih =>
    intro x hx0 hx1 hne
    have hsplit : (∀ j < k + 1, digitAt x j = 1) ↔
        digit x = 1 ∧ (∀ j < k, digitAt (shift x) j = 1) := by
      constructor
      · intro h
        refine ⟨by simpa [digitAt] using h 0 (by omega), fun j hj => ?_⟩
        have := h (j + 1) (by omega)
        simpa [digitAt, Function.iterate_succ_apply] using this
      · intro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa [digitAt] using h0
        | succ t =>
          have := hrest t (by omega)
          simpa [digitAt, Function.iterate_succ_apply] using this
    rw [hsplit]
    have ha : (0 : ℝ) < (Nat.fib (k + 1) : ℝ) / Nat.fib (k + 2) := by
      have h1 : (0 : ℝ) < Nat.fib (k + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have h2 : (0 : ℝ) < Nat.fib (k + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      exact div_pos h1 h2
    have hb : (0 : ℝ) < (Nat.fib (k + 2) : ℝ) / Nat.fib (k + 3) := by
      have h1 : (0 : ℝ) < Nat.fib (k + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      have h2 : (0 : ℝ) < Nat.fib (k + 3) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
      exact div_pos h1 h2
    have hhalf_min : (1 : ℝ) / 2 ≤
        min ((Nat.fib (k + 1) : ℝ) / Nat.fib (k + 2)) ((Nat.fib (k + 2) : ℝ) / Nat.fib (k + 3)) :=
      le_min (half_le_fib_ratio k) (half_le_fib_ratio (k + 1))
    constructor
    · intro ⟨hd1, hrest⟩
      have hhalf : (1 : ℝ) / 2 < x := (digit_eq_one_iff hx0 hx1).mp hd1
      have hsh : shift x = x⁻¹ - 1 := shift_of_digit_eq_one hd1
      have hsh0 : 0 < shift x := by
        rw [hsh]
        have : (1 : ℝ) < x⁻¹ := by rw [one_lt_inv₀ hx0]; exact hx1
        linarith
      have hsh1 : shift x < 1 := by
        rw [hsh]
        have : x⁻¹ < 2 := by rw [inv_lt_comm₀ hx0 (by norm_num : (0 : ℝ) < 2)]; linarith
        linarith
      have hsh_ne : ∀ j, shift x ≠ (Nat.fib j : ℝ) / Nat.fib (j + 1) := by
        intro j heq
        apply hne (j + 1)
        rw [hsh, ← fib_ratio_inv_sub_one j] at heq
        have hinv : x⁻¹ = ((Nat.fib (j + 1) : ℝ) / Nat.fib (j + 2))⁻¹ := by linarith
        exact inv_injective hinv
      have hbet := (ih (shift x) hsh0 hsh1 hsh_ne).mp hrest
      rw [hsh, ← fib_ratio_inv_sub_one (k + 1), ← fib_ratio_inv_sub_one k] at hbet
      exact (between_inv_sub_one ha hb hx0).mpr hbet
    · intro hbet
      have hhalf : (1 : ℝ) / 2 < x := lt_of_le_of_lt hhalf_min hbet.1
      have hd1 : digit x = 1 := (digit_eq_one_iff hx0 hx1).mpr hhalf
      have hsh : shift x = x⁻¹ - 1 := shift_of_digit_eq_one hd1
      have hsh0 : 0 < shift x := by
        rw [hsh]
        have : (1 : ℝ) < x⁻¹ := by rw [one_lt_inv₀ hx0]; exact hx1
        linarith
      have hsh1 : shift x < 1 := by
        rw [hsh]
        have : x⁻¹ < 2 := by rw [inv_lt_comm₀ hx0 (by norm_num : (0 : ℝ) < 2)]; linarith
        linarith
      have hsh_ne : ∀ j, shift x ≠ (Nat.fib j : ℝ) / Nat.fib (j + 1) := by
        intro j heq
        apply hne (j + 1)
        rw [hsh, ← fib_ratio_inv_sub_one j] at heq
        have hinv : x⁻¹ = ((Nat.fib (j + 1) : ℝ) / Nat.fib (j + 2))⁻¹ := by linarith
        exact inv_injective hinv
      refine ⟨hd1, (ih (shift x) hsh0 hsh1 hsh_ne).mpr ?_⟩
      have hbet' := (between_inv_sub_one ha hb hx0).mp hbet
      rwa [fib_ratio_inv_sub_one k, fib_ratio_inv_sub_one (k + 1), ← hsh] at hbet'

private lemma fracRoot_bounds {m : ℕ} (hm : ¬ IsSquare m) :
    0 < fracRoot m ∧ fracRoot m < 1 := by
  unfold fracRoot
  set a := m.sqrt
  have hle : a * a ≤ m := Nat.sqrt_le m
  have hlt : m < (a + 1) * (a + 1) := Nat.lt_succ_sqrt m
  have hne : a * a ≠ m := fun h => hm ⟨a, h.symm⟩
  have hlt1 : a * a < m := lt_of_le_of_ne hle hne
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hsq1 : (a : ℝ) < Real.sqrt m := by
    rw [Real.lt_sqrt ha0]
    exact_mod_cast (show a ^ 2 < m by simpa [sq] using hlt1)
  have hsq2 : Real.sqrt m < (a : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by linarith)]
    have : (m : ℝ) < ((a + 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast (show m < (a + 1) ^ 2 by simpa [sq] using hlt)
    push_cast at this
    exact this
  exact ⟨by linarith, by linarith⟩

private lemma fracRoot_ne_fib_ratio {m : ℕ} (hm : ¬ IsSquare m) (j : ℕ) :
    fracRoot m ≠ (Nat.fib j : ℝ) / Nat.fib (j + 1) := by
  intro heq
  unfold fracRoot at heq
  set a := m.sqrt
  set p := Nat.fib j
  set q := Nat.fib (j + 1)
  have hqpos : 0 < q := Nat.fib_pos.mpr (by omega)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have h1 : (q : ℝ) * Real.sqrt m = (q : ℝ) * a + p := by
    have : Real.sqrt m = (a : ℝ) + (p : ℝ) / q := by linarith
    rw [this]
    field_simp [ne_of_gt hqR]
  have h2R : ((q : ℝ) * Real.sqrt m) ^ 2 = ((q : ℝ) * a + p) ^ 2 := by rw [h1]
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at h2R
  have h2 : (q : ℤ) ^ 2 * (m : ℤ) = ((q : ℤ) * a + p) ^ 2 := by
    exact_mod_cast h2R
  have hcas := cassini j
  have hfib2 : (Nat.fib (j + 2) : ℤ) = p + q := by exact_mod_cast Nat.fib_add_two
  rw [hfib2] at hcas
  have hdvd : (q : ℤ) ∣ (-1 : ℤ) ^ j := by
    refine ⟨(q : ℤ) * a ^ 2 + 2 * a * p + q - p - q * m, ?_⟩
    nlinarith
  have hdvd1 : (q : ℤ) ∣ 1 := by
    have hsq : ((-1 : ℤ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [← hsq]
    exact dvd_pow hdvd (by norm_num)
  have hq1 : q = 1 := by
    have : (q : ℤ) ≤ 1 := Int.le_of_dvd (by norm_num) hdvd1
    omega
  rw [hq1] at h2
  simp only [Nat.cast_one, one_pow, one_mul] at h2
  have hm_eq : m = (a + p) * (a + p) := by
    have : (m : ℤ) = ((a + p : ℕ) : ℤ) * ((a + p : ℕ) : ℤ) := by
      push_cast; nlinarith
    exact_mod_cast this
  exact hm ⟨a + p, hm_eq⟩

private lemma sqrt_decomp_of_bounds {a r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * a) :
    (a ^ 2 + r).sqrt = a ∧ ¬ IsSquare (a ^ 2 + r) := by
  have hsq : (a ^ 2 + r).sqrt = a := by
    have hge : a ≤ (a ^ 2 + r).sqrt := Nat.le_sqrt.mpr (by nlinarith)
    have hlt : (a ^ 2 + r).sqrt < a + 1 := Nat.sqrt_lt.mpr (by nlinarith)
    omega
  refine ⟨hsq, fun ⟨b, hb⟩ => ?_⟩
  have h1 : a * a < b * b := by nlinarith
  have h2 : b * b < (a + 1) * (a + 1) := by nlinarith
  have hab : a < b := by nlinarith
  have hba : b < a + 1 := by nlinarith
  omega

private lemma fracRoot_between_iff {a r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2 * a)
    {L U : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) :
    (L < fracRoot (a ^ 2 + r) ∧ fracRoot (a ^ 2 + r) < U) ↔
      2 * (a : ℝ) * L + L ^ 2 < r ∧ (r : ℝ) < 2 * (a : ℝ) * U + U ^ 2 := by
  have hsq := (sqrt_decomp_of_bounds hr1 hr2).1
  unfold fracRoot
  rw [hsq]
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hcast : ((a ^ 2 + r : ℕ) : ℝ) = (a : ℝ) ^ 2 + r := by push_cast; ring
  constructor
  · intro ⟨h1, h2⟩
    have h1' : (a : ℝ) + L < Real.sqrt (a ^ 2 + r : ℕ) := by linarith
    have h2' : Real.sqrt (a ^ 2 + r : ℕ) < (a : ℝ) + U := by linarith
    rw [Real.lt_sqrt (by linarith), hcast] at h1'
    rw [Real.sqrt_lt' (by linarith), hcast] at h2'
    exact ⟨by nlinarith, by nlinarith⟩
  · intro ⟨h1, h2⟩
    have h1' : (a : ℝ) + L < Real.sqrt (a ^ 2 + r : ℕ) := by
      rw [Real.lt_sqrt (by linarith), hcast]; nlinarith
    have h2' : Real.sqrt (a ^ 2 + r : ℕ) < (a : ℝ) + U := by
      rw [Real.sqrt_lt' (by linarith), hcast]; nlinarith
    exact ⟨by linarith, by linarith⟩

private lemma fib_ratio_lt_of_even {k : ℕ} (hk : Even k) :
    (Nat.fib k : ℝ) / Nat.fib (k + 1) < (Nat.fib (k + 1) : ℝ) / Nat.fib (k + 2) := by
  have hpos1 : (0 : ℝ) < Nat.fib (k + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hpos2 : (0 : ℝ) < Nat.fib (k + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  rw [div_lt_div_iff₀ hpos1 hpos2]
  have hcas := cassini k
  rw [hk.neg_one_pow] at hcas
  have hcasR : (Nat.fib (k + 1) : ℝ) ^ 2 - (Nat.fib k : ℝ) * Nat.fib (k + 2) = 1 := by
    exact_mod_cast hcas
  nlinarith

private lemma fib_ratio_lt_of_odd {k : ℕ} (hk : Odd k) :
    (Nat.fib (k + 1) : ℝ) / Nat.fib (k + 2) < (Nat.fib k : ℝ) / Nat.fib (k + 1) := by
  have hpos1 : (0 : ℝ) < Nat.fib (k + 1) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  have hpos2 : (0 : ℝ) < Nat.fib (k + 2) := by exact_mod_cast Nat.fib_pos.mpr (by omega)
  rw [div_lt_div_iff₀ hpos2 hpos1]
  have hcas := cassini k
  rw [hk.neg_one_pow] at hcas
  have hcasR : (Nat.fib (k + 1) : ℝ) ^ 2 - (Nat.fib k : ℝ) * Nat.fib (k + 2) = -1 := by
    exact_mod_cast hcas
  nlinarith

private lemma selected_snd_odd (k : ℕ) : (selected (Nat.fib k) (Nat.fib (k + 1))).2 % 2 = 1 := by
  unfold selected
  split_ifs with h
  · exact h
  · dsimp only
    have hfib : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
    have hnb := fib_not_both_even (k + 1)
    omega

private lemma eligible_candidate (k : ℕ) : eligible (k + 1) (candidate k) := by
  set p := Nat.fib k
  set q := Nat.fib (k + 1)
  have hfib2 : Nat.fib (k + 2) = p + q := Nat.fib_add_two
  have hqpos : 0 < q := Nat.fib_pos.mpr (by omega)
  have hpqpos : 0 < p + q := by omega
  have hpq_le : p ≤ q := fib_mono_succ k
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hpqR : (0 : ℝ) < (p + q : ℕ) := by exact_mod_cast hpqpos
  set z := selected p q
  set a := (z.2 + 1) / 2
  set r := z.1 + 1
  have hzodd : z.2 % 2 = 1 := selected_snd_odd k
  have h2a : 2 * a = z.2 + 1 := by omega
  have hzle : z.1 ≤ z.2 := by
    simp only [z, selected]
    split_ifs <;> omega
  have hr1 : 1 ≤ r := by omega
  have hr2 : r ≤ 2 * a := by omega
  have hcand : candidate k = a ^ 2 + r := by
    simp only [candidate, radicand, z, a, r]
    ring
  have hnsq : ¬ IsSquare (candidate k) := by
    rw [hcand]
    exact (sqrt_decomp_of_bounds hr1 hr2).2
  refine ⟨hnsq, ?_⟩
  rw [hasDenominators_succ_iff]
  have hbnd := fracRoot_bounds hnsq
  have hne := fracRoot_ne_fib_ratio hnsq
  rw [all_digits_one_iff k (fracRoot (candidate k)) hbnd.1 hbnd.2 hne]
  rw [hcand]
  have hcas := cassini k
  have hfib2Z : (Nat.fib (k + 2) : ℤ) = (p : ℤ) + q := by exact_mod_cast hfib2
  rw [hfib2Z] at hcas
  have h2aZ : 2 * (a : ℤ) = (z.2 : ℤ) + 1 := by exact_mod_cast h2a
  have hrZ : (r : ℤ) = (z.1 : ℤ) + 1 := by exact_mod_cast (rfl : r = z.1 + 1)
  have hrat1 : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
  have hrat2 : (0 : ℝ) ≤ (q : ℝ) / (p + q : ℕ) := by positivity
  rcases Nat.even_or_odd k with hk | hk
  · have hlt := fib_ratio_lt_of_even hk
    rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
    rw [hfib2, fracRoot_between_iff hr1 hr2 hrat1 hrat2]
    rw [hk.neg_one_pow] at hcas
    have hqZ : (0 : ℤ) < q := by exact_mod_cast hqpos
    have hpqZ : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast hpqpos
    have hloZ : 2 * (a : ℤ) * p * q + (p : ℤ) ^ 2 < (r : ℤ) * (q : ℤ) ^ 2 := by
      simp only [z, selected] at h2aZ hrZ
      split_ifs at h2aZ hrZ with hqodd
      · dsimp only at h2aZ hrZ
        have hid : (r : ℤ) * (q : ℤ) ^ 2 - (2 * (a : ℤ) * p * q + (p : ℤ) ^ 2) =
            (q : ℤ) ^ 2 - (p : ℤ) * (p + q) := by
          have : (r : ℤ) * (q : ℤ) ^ 2 - (2 * (a : ℤ)) * p * q - (p : ℤ) ^ 2 =
              ((p : ℤ) + 1) * (q : ℤ) ^ 2 - ((q : ℤ) + 1) * p * q - (p : ℤ) ^ 2 := by
            rw [hrZ, h2aZ]
          linarith [this, show ((p : ℤ) + 1) * (q : ℤ) ^ 2 - ((q : ℤ) + 1) * p * q - (p : ℤ) ^ 2 =
              (q : ℤ) ^ 2 - (p : ℤ) * (p + q) by ring]
        linarith only [hid, hcas]
      · dsimp only at h2aZ hrZ; push_cast at h2aZ
        have hid : (r : ℤ) * (q : ℤ) ^ 2 - (2 * (a : ℤ) * p * q + (p : ℤ) ^ 2) =
            ((q : ℤ) + 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) := by
          have : (r : ℤ) * (q : ℤ) ^ 2 - (2 * (a : ℤ)) * p * q - (p : ℤ) ^ 2 =
              ((q : ℤ) + 1) * (q : ℤ) ^ 2 - ((p : ℤ) + q + 1) * p * q - (p : ℤ) ^ 2 := by
            rw [hrZ, h2aZ]
          linarith [this, show ((q : ℤ) + 1) * (q : ℤ) ^ 2 - ((p : ℤ) + q + 1) * p * q - (p : ℤ) ^ 2 =
              ((q : ℤ) + 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) by ring]
        rw [hcas] at hid
        linarith only [hid, hqZ]
    have hhiZ : (r : ℤ) * ((p : ℤ) + q) ^ 2 < 2 * (a : ℤ) * q * (p + q) + (q : ℤ) ^ 2 := by
      simp only [z, selected] at h2aZ hrZ
      split_ifs at h2aZ hrZ with hqodd
      · dsimp only at h2aZ hrZ
        have hid : 2 * (a : ℤ) * q * (p + q) + (q : ℤ) ^ 2 - (r : ℤ) * ((p : ℤ) + q) ^ 2 =
            ((p : ℤ) + q + 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) := by
          have : (2 * (a : ℤ)) * q * (p + q) + (q : ℤ) ^ 2 - (r : ℤ) * ((p : ℤ) + q) ^ 2 =
              ((q : ℤ) + 1) * q * (p + q) + (q : ℤ) ^ 2 - ((p : ℤ) + 1) * ((p : ℤ) + q) ^ 2 := by
            rw [hrZ, h2aZ]
          linarith [this, show ((q : ℤ) + 1) * q * (p + q) + (q : ℤ) ^ 2 - ((p : ℤ) + 1) * ((p : ℤ) + q) ^ 2 =
              ((p : ℤ) + q + 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) by ring]
        rw [hcas] at hid
        linarith only [hid, hpqZ]
      · dsimp only at h2aZ hrZ; push_cast at h2aZ
        have hid : 2 * (a : ℤ) * q * (p + q) + (q : ℤ) ^ 2 - (r : ℤ) * ((p : ℤ) + q) ^ 2 =
            (q : ℤ) ^ 2 - (p : ℤ) * (p + q) := by
          have : (2 * (a : ℤ)) * q * (p + q) + (q : ℤ) ^ 2 - (r : ℤ) * ((p : ℤ) + q) ^ 2 =
              ((p : ℤ) + q + 1) * q * (p + q) + (q : ℤ) ^ 2 - ((q : ℤ) + 1) * ((p : ℤ) + q) ^ 2 := by
            rw [hrZ, h2aZ]
          linarith [this, show ((p : ℤ) + q + 1) * q * (p + q) + (q : ℤ) ^ 2 - ((q : ℤ) + 1) * ((p : ℤ) + q) ^ 2 =
              (q : ℤ) ^ 2 - (p : ℤ) * (p + q) by ring]
        linarith only [hid, hcas]
    have hloR : 2 * (a : ℝ) * p * q + (p : ℝ) ^ 2 < (r : ℝ) * (q : ℝ) ^ 2 := by
      exact_mod_cast hloZ
    have hhiR : (r : ℝ) * ((p : ℝ) + q) ^ 2 < 2 * (a : ℝ) * q * (p + q) + (q : ℝ) ^ 2 := by
      exact_mod_cast hhiZ
    constructor
    · have : (2 * (a : ℝ) * ((p : ℝ) / q) + ((p : ℝ) / q) ^ 2) * (q : ℝ) ^ 2 < (r : ℝ) * (q : ℝ) ^ 2 := by
        have hcalc : (2 * (a : ℝ) * ((p : ℝ) / q) + ((p : ℝ) / q) ^ 2) * (q : ℝ) ^ 2 =
            2 * (a : ℝ) * p * q + (p : ℝ) ^ 2 := by field_simp [ne_of_gt hqR]
        rw [hcalc]; exact hloR
      exact lt_of_mul_lt_mul_right this (by positivity)
    · have hpqR' : (0 : ℝ) < (p : ℝ) + q := by exact_mod_cast hpqpos
      have : (r : ℝ) * ((p : ℝ) + q) ^ 2 <
          (2 * (a : ℝ) * ((q : ℝ) / ((p : ℝ) + q)) + ((q : ℝ) / ((p : ℝ) + q)) ^ 2) * ((p : ℝ) + q) ^ 2 := by
        have hcalc : (2 * (a : ℝ) * ((q : ℝ) / ((p : ℝ) + q)) + ((q : ℝ) / ((p : ℝ) + q)) ^ 2) * ((p : ℝ) + q) ^ 2 =
            2 * (a : ℝ) * q * ((p : ℝ) + q) + (q : ℝ) ^ 2 := by field_simp [ne_of_gt hpqR']
        rw [hcalc]; exact hhiR
      have hres := lt_of_mul_lt_mul_right this (by positivity)
      simpa [Nat.cast_add] using hres
  · have hlt := fib_ratio_lt_of_odd hk
    rw [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    rw [hfib2, fracRoot_between_iff hr1 hr2 hrat2 hrat1]
    rw [hk.neg_one_pow] at hcas
    have hqZ : (0 : ℤ) < q := by exact_mod_cast hqpos
    have hpqZ : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast hpqpos
    have hloZ : 2 * (a : ℤ) * q * (p + q) + (q : ℤ) ^ 2 < (r : ℤ) * ((p : ℤ) + q) ^ 2 := by
      simp only [z, selected] at h2aZ hrZ
      split_ifs at h2aZ hrZ with hqodd
      · dsimp only at h2aZ hrZ
        have hid : (r : ℤ) * ((p : ℤ) + q) ^ 2 - (2 * (a : ℤ) * q * (p + q) + (q : ℤ) ^ 2) =
            -((p : ℤ) + q + 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) := by
          have : (r : ℤ) * ((p : ℤ) + q) ^ 2 - (2 * (a : ℤ)) * q * (p + q) - (q : ℤ) ^ 2 =
              ((p : ℤ) + 1) * ((p : ℤ) + q) ^ 2 - ((q : ℤ) + 1) * q * (p + q) - (q : ℤ) ^ 2 := by
            rw [hrZ, h2aZ]
          linarith [this, show ((p : ℤ) + 1) * ((p : ℤ) + q) ^ 2 - ((q : ℤ) + 1) * q * (p + q) - (q : ℤ) ^ 2 =
              -((p : ℤ) + q + 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) by ring]
        rw [hcas] at hid
        linarith only [hid, hpqZ]
      · dsimp only at h2aZ hrZ; push_cast at h2aZ
        have hid : (r : ℤ) * ((p : ℤ) + q) ^ 2 - (2 * (a : ℤ) * q * (p + q) + (q : ℤ) ^ 2) =
            -((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) := by
          have : (r : ℤ) * ((p : ℤ) + q) ^ 2 - (2 * (a : ℤ)) * q * (p + q) - (q : ℤ) ^ 2 =
              ((q : ℤ) + 1) * ((p : ℤ) + q) ^ 2 - ((p : ℤ) + q + 1) * q * (p + q) - (q : ℤ) ^ 2 := by
            rw [hrZ, h2aZ]
          linarith [this, show ((q : ℤ) + 1) * ((p : ℤ) + q) ^ 2 - ((p : ℤ) + q + 1) * q * (p + q) - (q : ℤ) ^ 2 =
              -((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) by ring]
        linarith only [hid, hcas]
    have hhiZ : (r : ℤ) * (q : ℤ) ^ 2 < 2 * (a : ℤ) * p * q + (p : ℤ) ^ 2 := by
      simp only [z, selected] at h2aZ hrZ
      split_ifs at h2aZ hrZ with hqodd
      · dsimp only at h2aZ hrZ
        have hid : 2 * (a : ℤ) * p * q + (p : ℤ) ^ 2 - (r : ℤ) * (q : ℤ) ^ 2 =
            -((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) := by
          have : (2 * (a : ℤ)) * p * q + (p : ℤ) ^ 2 - (r : ℤ) * (q : ℤ) ^ 2 =
              ((q : ℤ) + 1) * p * q + (p : ℤ) ^ 2 - ((p : ℤ) + 1) * (q : ℤ) ^ 2 := by
            rw [hrZ, h2aZ]
          linarith [this, show ((q : ℤ) + 1) * p * q + (p : ℤ) ^ 2 - ((p : ℤ) + 1) * (q : ℤ) ^ 2 =
              -((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) by ring]
        linarith only [hid, hcas]
      · dsimp only at h2aZ hrZ; push_cast at h2aZ
        have hid : 2 * (a : ℤ) * p * q + (p : ℤ) ^ 2 - (r : ℤ) * (q : ℤ) ^ 2 =
            -((q : ℤ) + 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) := by
          have : (2 * (a : ℤ)) * p * q + (p : ℤ) ^ 2 - (r : ℤ) * (q : ℤ) ^ 2 =
              ((p : ℤ) + q + 1) * p * q + (p : ℤ) ^ 2 - ((q : ℤ) + 1) * (q : ℤ) ^ 2 := by
            rw [hrZ, h2aZ]
          linarith [this, show ((p : ℤ) + q + 1) * p * q + (p : ℤ) ^ 2 - ((q : ℤ) + 1) * (q : ℤ) ^ 2 =
              -((q : ℤ) + 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q)) by ring]
        rw [hcas] at hid
        linarith only [hid, hqZ]
    have hloR : 2 * (a : ℝ) * q * (p + q) + (q : ℝ) ^ 2 < (r : ℝ) * ((p : ℝ) + q) ^ 2 := by
      exact_mod_cast hloZ
    have hhiR : (r : ℝ) * (q : ℝ) ^ 2 < 2 * (a : ℝ) * p * q + (p : ℝ) ^ 2 := by
      exact_mod_cast hhiZ
    constructor
    · have hpqR' : (0 : ℝ) < (p : ℝ) + q := by exact_mod_cast hpqpos
      have : (2 * (a : ℝ) * ((q : ℝ) / ((p : ℝ) + q)) + ((q : ℝ) / ((p : ℝ) + q)) ^ 2) * ((p : ℝ) + q) ^ 2 <
          (r : ℝ) * ((p : ℝ) + q) ^ 2 := by
        have hcalc : (2 * (a : ℝ) * ((q : ℝ) / ((p : ℝ) + q)) + ((q : ℝ) / ((p : ℝ) + q)) ^ 2) * ((p : ℝ) + q) ^ 2 =
            2 * (a : ℝ) * q * ((p : ℝ) + q) + (q : ℝ) ^ 2 := by field_simp [ne_of_gt hpqR']
        rw [hcalc]; exact hloR
      have hres := lt_of_mul_lt_mul_right this (by positivity)
      simpa [Nat.cast_add] using hres
    · have : (r : ℝ) * (q : ℝ) ^ 2 <
          (2 * (a : ℝ) * ((p : ℝ) / q) + ((p : ℝ) / q) ^ 2) * (q : ℝ) ^ 2 := by
        have hcalc : (2 * (a : ℝ) * ((p : ℝ) / q) + ((p : ℝ) / q) ^ 2) * (q : ℝ) ^ 2 =
            2 * (a : ℝ) * p * q + (p : ℝ) ^ 2 := by field_simp [ne_of_gt hqR]
        rw [hcalc]; exact hhiR
      exact lt_of_mul_lt_mul_right this (by positivity)

private lemma candidate_le_of_eligible (k m : ℕ) (hm : eligible (k + 1) m) :
    candidate k ≤ m := by
  set p := Nat.fib k
  set q := Nat.fib (k + 1)
  have hfib2 : Nat.fib (k + 2) = p + q := Nat.fib_add_two
  have hqpos : 0 < q := Nat.fib_pos.mpr (by omega)
  have hpqpos : 0 < p + q := by omega
  have hpq_le : p ≤ q := fib_mono_succ k
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hpqR' : (0 : ℝ) < (p : ℝ) + q := by exact_mod_cast hpqpos
  set a := m.sqrt
  have hle : a * a ≤ m := Nat.sqrt_le m
  have hlt : m < (a + 1) * (a + 1) := Nat.lt_succ_sqrt m
  have hne_sq : a * a ≠ m := fun h => hm.1 ⟨a, h.symm⟩
  set r := m - a ^ 2
  have hm_eq : m = a ^ 2 + r := by
    have : a ^ 2 ≤ m := by simpa [sq] using hle
    omega
  have hr1 : 1 ≤ r := by
    have : a ^ 2 < m := by simpa [sq] using lt_of_le_of_ne hle hne_sq
    omega
  have hr2 : r ≤ 2 * a := by nlinarith
  have hdig : ∀ j < k, digitAt (fracRoot m) j = 1 :=
    (hasDenominators_succ_iff k (fracRoot m)).mp hm.2
  have hbnd := fracRoot_bounds hm.1
  have hne := fracRoot_ne_fib_ratio hm.1
  have hbet := (all_digits_one_iff k (fracRoot m) hbnd.1 hbnd.2 hne).mp hdig
  rw [hm_eq] at hbet
  have hcas := cassini k
  have hfib2Z : (Nat.fib (k + 2) : ℤ) = (p : ℤ) + q := by exact_mod_cast hfib2
  rw [hfib2Z] at hcas
  have hrat1 : (0 : ℝ) ≤ (p : ℝ) / q := by positivity
  have hrat2 : (0 : ℝ) ≤ (q : ℝ) / (p + q : ℕ) := by positivity
  have hcd : ∃ c d : ℤ, 0 ≤ c ∧ 0 ≤ d ∧
      2 * (a : ℤ) = 1 + (q : ℤ) * c + ((p : ℤ) + q) * d ∧
      (r : ℤ) = 1 + (p : ℤ) * c + (q : ℤ) * d := by
    rcases Nat.even_or_odd k with hk | hk
    · have hlt' := fib_ratio_lt_of_even hk
      rw [min_eq_left (le_of_lt hlt'), max_eq_right (le_of_lt hlt')] at hbet
      rw [hfib2, fracRoot_between_iff hr1 hr2 hrat1 hrat2] at hbet
      rw [hk.neg_one_pow] at hcas
      have hloR : 2 * (a : ℝ) * p * q + (p : ℝ) ^ 2 < (r : ℝ) * (q : ℝ) ^ 2 := by
        have := mul_lt_mul_of_pos_right hbet.1 (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)
        have hcalc : (2 * (a : ℝ) * ((p : ℝ) / q) + ((p : ℝ) / q) ^ 2) * (q : ℝ) ^ 2 =
            2 * (a : ℝ) * p * q + (p : ℝ) ^ 2 := by field_simp [ne_of_gt hqR]
        linarith
      have hhiR : (r : ℝ) * ((p : ℝ) + q) ^ 2 < 2 * (a : ℝ) * q * ((p : ℝ) + q) + (q : ℝ) ^ 2 := by
        have hbet2 : (r : ℝ) < 2 * (a : ℝ) * ((q : ℝ) / ((p : ℝ) + q)) + ((q : ℝ) / ((p : ℝ) + q)) ^ 2 := by
          simpa [Nat.cast_add] using hbet.2
        have := mul_lt_mul_of_pos_right hbet2 (by positivity : (0 : ℝ) < ((p : ℝ) + q) ^ 2)
        have hcalc : (2 * (a : ℝ) * ((q : ℝ) / ((p : ℝ) + q)) + ((q : ℝ) / ((p : ℝ) + q)) ^ 2) * ((p : ℝ) + q) ^ 2 =
            2 * (a : ℝ) * q * ((p : ℝ) + q) + (q : ℝ) ^ 2 := by field_simp [ne_of_gt hpqR']
        linarith
      have hloZ : 2 * (a : ℤ) * p * q + (p : ℤ) ^ 2 < (r : ℤ) * (q : ℤ) ^ 2 := by
        exact_mod_cast hloR
      have hhiZ : (r : ℤ) * ((p : ℤ) + q) ^ 2 < 2 * (a : ℤ) * q * ((p : ℤ) + q) + (q : ℤ) ^ 2 := by
        exact_mod_cast hhiR
      refine ⟨2 * (a : ℤ) * q - ((p : ℤ) + q) * r + p,
              (q : ℤ) * r - 2 * (a : ℤ) * p - q + p, ?_, ?_, ?_, ?_⟩
      · have hid : 1 + ((p : ℤ) + q) * (2 * (a : ℤ) * q - ((p : ℤ) + q) * r + p) =
            (2 * (a : ℤ) * q * ((p : ℤ) + q) + (q : ℤ) ^ 2 - (r : ℤ) * ((p : ℤ) + q) ^ 2) -
            ((q : ℤ) ^ 2 - (p : ℤ) * (p + q) - 1) := by ring
        have hmul : 0 < 1 + ((p : ℤ) + q) * (2 * (a : ℤ) * q - ((p : ℤ) + q) * r + p) := by
          linarith only [hid, hhiZ, hcas]
        have hposZ : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast hpqpos
        by_contra hx
        have : ((p : ℤ) + q) * (2 * (a : ℤ) * q - ((p : ℤ) + q) * r + p) ≤ -((p : ℤ) + q) := by
          nlinarith only [hx, hposZ]
        linarith only [hmul, hposZ, this]
      · have hid : 1 + (q : ℤ) * ((q : ℤ) * r - 2 * (a : ℤ) * p - q + p) =
            ((r : ℤ) * (q : ℤ) ^ 2 - 2 * (a : ℤ) * p * q - (p : ℤ) ^ 2) -
            ((q : ℤ) ^ 2 - (p : ℤ) * (p + q) - 1) := by ring
        have hmul : 0 < 1 + (q : ℤ) * ((q : ℤ) * r - 2 * (a : ℤ) * p - q + p) := by
          linarith only [hid, hloZ, hcas]
        have hposZ : (0 : ℤ) < q := by exact_mod_cast hqpos
        by_contra hx
        have : (q : ℤ) * ((q : ℤ) * r - 2 * (a : ℤ) * p - q + p) ≤ -(q : ℤ) := by
          nlinarith only [hx, hposZ]
        linarith only [hmul, hposZ, this]
      · have hid : 1 + (q : ℤ) * (2 * (a : ℤ) * q - ((p : ℤ) + q) * r + p) +
            ((p : ℤ) + q) * ((q : ℤ) * r - 2 * (a : ℤ) * p - q + p) - 2 * (a : ℤ) =
            (2 * (a : ℤ) - 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q) - 1) := by ring
        rw [hcas] at hid
        linarith only [hid]
      · have hid : 1 + (p : ℤ) * (2 * (a : ℤ) * q - ((p : ℤ) + q) * r + p) +
            (q : ℤ) * ((q : ℤ) * r - 2 * (a : ℤ) * p - q + p) - (r : ℤ) =
            ((r : ℤ) - 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q) - 1) := by ring
        rw [hcas] at hid
        linarith only [hid]
    · have hlt' := fib_ratio_lt_of_odd hk
      rw [min_eq_right (le_of_lt hlt'), max_eq_left (le_of_lt hlt')] at hbet
      rw [hfib2, fracRoot_between_iff hr1 hr2 hrat2 hrat1] at hbet
      rw [hk.neg_one_pow] at hcas
      have hloR : 2 * (a : ℝ) * q * ((p : ℝ) + q) + (q : ℝ) ^ 2 < (r : ℝ) * ((p : ℝ) + q) ^ 2 := by
        have hbet1 : 2 * (a : ℝ) * ((q : ℝ) / ((p : ℝ) + q)) + ((q : ℝ) / ((p : ℝ) + q)) ^ 2 < (r : ℝ) := by
          simpa [Nat.cast_add] using hbet.1
        have := mul_lt_mul_of_pos_right hbet1 (by positivity : (0 : ℝ) < ((p : ℝ) + q) ^ 2)
        have hcalc : (2 * (a : ℝ) * ((q : ℝ) / ((p : ℝ) + q)) + ((q : ℝ) / ((p : ℝ) + q)) ^ 2) * ((p : ℝ) + q) ^ 2 =
            2 * (a : ℝ) * q * ((p : ℝ) + q) + (q : ℝ) ^ 2 := by field_simp [ne_of_gt hpqR']
        linarith
      have hhiR : (r : ℝ) * (q : ℝ) ^ 2 < 2 * (a : ℝ) * p * q + (p : ℝ) ^ 2 := by
        have := mul_lt_mul_of_pos_right hbet.2 (by positivity : (0 : ℝ) < (q : ℝ) ^ 2)
        have hcalc : (2 * (a : ℝ) * ((p : ℝ) / q) + ((p : ℝ) / q) ^ 2) * (q : ℝ) ^ 2 =
            2 * (a : ℝ) * p * q + (p : ℝ) ^ 2 := by field_simp [ne_of_gt hqR]
        linarith
      have hloZ : 2 * (a : ℤ) * q * ((p : ℤ) + q) + (q : ℤ) ^ 2 < (r : ℤ) * ((p : ℤ) + q) ^ 2 := by
        exact_mod_cast hloR
      have hhiZ : (r : ℤ) * (q : ℤ) ^ 2 < 2 * (a : ℤ) * p * q + (p : ℤ) ^ 2 := by
        exact_mod_cast hhiR
      refine ⟨((p : ℤ) + q) * r - 2 * (a : ℤ) * q - p,
              2 * (a : ℤ) * p - (q : ℤ) * r + q - p, ?_, ?_, ?_, ?_⟩
      · have hid : 1 + ((p : ℤ) + q) * (((p : ℤ) + q) * r - 2 * (a : ℤ) * q - p) =
            ((r : ℤ) * ((p : ℤ) + q) ^ 2 - 2 * (a : ℤ) * q * ((p : ℤ) + q) - (q : ℤ) ^ 2) +
            ((q : ℤ) ^ 2 - (p : ℤ) * (p + q) + 1) := by ring
        have hmul : 0 < 1 + ((p : ℤ) + q) * (((p : ℤ) + q) * r - 2 * (a : ℤ) * q - p) := by
          linarith only [hid, hloZ, hcas]
        have hposZ : (0 : ℤ) < (p : ℤ) + q := by exact_mod_cast hpqpos
        by_contra hx
        have : ((p : ℤ) + q) * (((p : ℤ) + q) * r - 2 * (a : ℤ) * q - p) ≤ -((p : ℤ) + q) := by
          nlinarith only [hx, hposZ]
        linarith only [hmul, hposZ, this]
      · have hid : 1 + (q : ℤ) * (2 * (a : ℤ) * p - (q : ℤ) * r + q - p) =
            (2 * (a : ℤ) * p * q + (p : ℤ) ^ 2 - (r : ℤ) * (q : ℤ) ^ 2) +
            ((q : ℤ) ^ 2 - (p : ℤ) * (p + q) + 1) := by ring
        have hmul : 0 < 1 + (q : ℤ) * (2 * (a : ℤ) * p - (q : ℤ) * r + q - p) := by
          linarith only [hid, hhiZ, hcas]
        have hposZ : (0 : ℤ) < q := by exact_mod_cast hqpos
        by_contra hx
        have : (q : ℤ) * (2 * (a : ℤ) * p - (q : ℤ) * r + q - p) ≤ -(q : ℤ) := by
          nlinarith only [hx, hposZ]
        linarith only [hmul, hposZ, this]
      · have hid : 1 + (q : ℤ) * (((p : ℤ) + q) * r - 2 * (a : ℤ) * q - p) +
            ((p : ℤ) + q) * (2 * (a : ℤ) * p - (q : ℤ) * r + q - p) - 2 * (a : ℤ) =
            -(2 * (a : ℤ) - 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q) + 1) := by ring
        rw [hcas] at hid
        linarith only [hid]
      · have hid : 1 + (p : ℤ) * (((p : ℤ) + q) * r - 2 * (a : ℤ) * q - p) +
            (q : ℤ) * (2 * (a : ℤ) * p - (q : ℤ) * r + q - p) - (r : ℤ) =
            -((r : ℤ) - 1) * ((q : ℤ) ^ 2 - (p : ℤ) * (p + q) + 1) := by ring
        rw [hcas] at hid
        linarith only [hid]
  rcases hcd with ⟨c, d, hc0, hd0, h2a, hr⟩
  rw [hm_eq]
  unfold candidate selected radicand
  have hpZ : (0 : ℤ) ≤ p := Nat.cast_nonneg p
  have hqZ : (0 : ℤ) ≤ q := Nat.cast_nonneg q
  have hpq_leZ : (p : ℤ) ≤ q := by exact_mod_cast hpq_le
  split_ifs with hqodd
  · dsimp only
    have hcd_pos : 1 ≤ c ∨ 1 ≤ d := by
      by_contra h
      have hc_zero : c = 0 := by omega
      have hd_zero : d = 0 := by omega
      rw [hc_zero, hd_zero] at h2a
      omega
    have ha_ge : (q + 1) / 2 ≤ a := by
      have : (q : ℤ) + 1 ≤ 2 * (a : ℤ) := by
        rcases hcd_pos with hc1 | hd1
        · nlinarith only [h2a, hc1, hd0, hpZ, hqZ]
        · nlinarith only [h2a, hc0, hd1, hpZ, hqZ]
      omega
    have hr_ge : p + 1 ≤ r := by
      have : (p : ℤ) + 1 ≤ (r : ℤ) := by
        rcases hcd_pos with hc1 | hd1
        · nlinarith only [hr, hc1, hd0, hpZ, hqZ]
        · nlinarith only [hr, hc0, hd1, hpZ, hqZ, hpq_leZ]
      omega
    have ha2 : ((q + 1) / 2) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha_ge 2
    show ((q + 1) / 2) ^ 2 + p + 1 ≤ a ^ 2 + r
    omega
  · dsimp only
    have hnb := fib_not_both_even (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl, hfib2] at hnb
    have hpq_odd : (p + q) % 2 = 1 := by omega
    have hd1 : 1 ≤ d := by
      by_contra h
      have hd_zero : d = 0 := by omega
      rw [hd_zero] at h2a
      have hqeven : (q : ℤ) % 2 = 0 := by omega
      have hmul_even : ((q : ℤ) * c) % 2 = 0 := by rw [Int.mul_emod, hqeven]; norm_num
      omega
    have ha_ge : (p + q + 1) / 2 ≤ a := by
      have : (p : ℤ) + q + 1 ≤ 2 * (a : ℤ) := by
        nlinarith only [h2a, hc0, hd1, hpZ, hqZ]
      omega
    have hr_ge : q + 1 ≤ r := by
      have : (q : ℤ) + 1 ≤ (r : ℤ) := by
        nlinarith only [hr, hc0, hd1, hpZ, hqZ]
      omega
    have ha2 : ((p + q + 1) / 2) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left ha_ge 2
    show ((p + q + 1) / 2) ^ 2 + q + 1 ≤ a ^ 2 + r
    omega

private lemma sequence_eq_candidate (k : ℕ) : sequence (k + 1) = candidate k := by
  unfold sequence
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  apply le_antisymm
  · exact Nat.sInf_le (eligible_candidate k)
  · exact le_csInf ⟨candidate k, eligible_candidate k⟩ (fun m hm => candidate_le_of_eligible k m hm)

private def gAux (j : ℕ) : ℤ :=
  (Nat.fib (j + 1) : ℤ) ^ 2 + 2 * (Nat.fib (j + 1) : ℤ) + 4 * (Nat.fib j : ℤ) + 5

private lemma four_mul_candidate_of_odd {k : ℕ} (h : Nat.fib (k + 1) % 2 = 1) :
    4 * (candidate k : ℤ) = gAux k := by
  have h2 : 2 * ((Nat.fib (k + 1) + 1) / 2) = Nat.fib (k + 1) + 1 := by omega
  have h2Z : 2 * (((Nat.fib (k + 1) + 1) / 2 : ℕ) : ℤ) = (Nat.fib (k + 1) : ℤ) + 1 := by
    exact_mod_cast h2
  simp only [candidate, selected, h, ↓reduceIte, radicand, gAux]
  push_cast
  nlinarith

private lemma four_mul_candidate_of_even {k : ℕ} (h : Nat.fib (k + 1) % 2 = 0) :
    4 * (candidate k : ℤ) = gAux (k + 1) := by
  have hfib2 : Nat.fib (k + 2) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  have hnb := fib_not_both_even (k + 1)
  rw [show k + 1 + 1 = k + 2 from rfl, hfib2] at hnb
  have hodd : (Nat.fib k + Nat.fib (k + 1)) % 2 = 1 := by omega
  have h2 : 2 * ((Nat.fib k + Nat.fib (k + 1) + 1) / 2) = Nat.fib k + Nat.fib (k + 1) + 1 := by omega
  have h2Z : 2 * (((Nat.fib k + Nat.fib (k + 1) + 1) / 2 : ℕ) : ℤ) = (Nat.fib (k + 2) : ℤ) + 1 := by
    rw [hfib2]; exact_mod_cast h2
  have hne : ¬ (Nat.fib (k + 1) % 2 = 1) := by omega
  simp only [candidate, selected, hne, ↓reduceIte, radicand, gAux]
  push_cast
  nlinarith

private lemma fib_add_shift_pair (j m : ℕ) :
    (Nat.fib (j + m + 1) : ℤ) =
      (Nat.fib (m + 1) : ℤ) * Nat.fib (j + 1) + (Nat.fib m : ℤ) * Nat.fib j ∧
    (Nat.fib (j + m + 2) : ℤ) =
      (Nat.fib (m + 2) : ℤ) * Nat.fib (j + 1) + (Nat.fib (m + 1) : ℤ) * Nat.fib j := by
  induction m with
  | zero =>
    have h2 : (Nat.fib (j + 2) : ℤ) = Nat.fib j + Nat.fib (j + 1) := by
      exact_mod_cast Nat.fib_add_two
    have hf0 : Nat.fib 0 = 0 := rfl
    have hf1 : Nat.fib 1 = 1 := rfl
    have hf2 : Nat.fib 2 = 1 := rfl
    simp only [Nat.add_zero, hf0, hf1, hf2]
    push_cast
    exact ⟨by ring, by linarith⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 : (Nat.fib (j + (m + 1) + 2) : ℤ) = Nat.fib (j + m + 1) + Nat.fib (j + m + 2) := by
      exact_mod_cast (Nat.fib_add_two (n := j + m + 1))
    have h2 : (Nat.fib (m + 3) : ℤ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
      exact_mod_cast (Nat.fib_add_two (n := m + 1))
    have h3 : (Nat.fib (m + 2) : ℤ) = Nat.fib m + Nat.fib (m + 1) := by
      exact_mod_cast (Nat.fib_add_two (n := m))
    nlinarith [ih.1, ih.2]

private lemma fib_add_shift (j m : ℕ) :
    (Nat.fib (j + m + 1) : ℤ) =
      (Nat.fib (m + 1) : ℤ) * Nat.fib (j + 1) + (Nat.fib m : ℤ) * Nat.fib j :=
  (fib_add_shift_pair j m).1

private lemma gAux_step3_rec (j : ℕ) :
    gAux (j + 15) - 21 * gAux (j + 12) + 50 * gAux (j + 9) + 86 * gAux (j + 6) +
      13 * gAux (j + 3) - gAux j = 640 := by
  have h3 := fib_add_shift j 2
  have h4 := fib_add_shift j 3
  have h6 := fib_add_shift j 5
  have h7 := fib_add_shift j 6
  have h9 := fib_add_shift j 8
  have h10 := fib_add_shift j 9
  have h12 := fib_add_shift j 11
  have h13 := fib_add_shift j 12
  have h15 := fib_add_shift j 14
  have h16 := fib_add_shift j 15
  have hf : Nat.fib 2 = 1 ∧ Nat.fib 3 = 2 ∧ Nat.fib 4 = 3 ∧ Nat.fib 5 = 5 ∧
      Nat.fib 6 = 8 ∧ Nat.fib 7 = 13 ∧ Nat.fib 8 = 21 ∧ Nat.fib 9 = 34 ∧
      Nat.fib 10 = 55 ∧ Nat.fib 11 = 89 ∧ Nat.fib 12 = 144 ∧ Nat.fib 13 = 233 ∧
      Nat.fib 14 = 377 ∧ Nat.fib 15 = 610 ∧ Nat.fib 16 = 987 := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [gAux]
  rw [show j + 15 + 1 = j + 15 + 1 from rfl, h16,
      show j + 15 = j + 14 + 1 from rfl, h15,
      show j + 12 + 1 = j + 12 + 1 from rfl, h13,
      show j + 12 = j + 11 + 1 from rfl, h12,
      show j + 9 + 1 = j + 9 + 1 from rfl, h10,
      show j + 9 = j + 8 + 1 from rfl, h9,
      show j + 6 + 1 = j + 6 + 1 from rfl, h7,
      show j + 6 = j + 5 + 1 from rfl, h6,
      show j + 3 + 1 = j + 3 + 1 from rfl, h4,
      show j + 3 = j + 2 + 1 from rfl, h3]
  simp only [hf]
  push_cast
  ring

private lemma candidate_step3_rec (k : ℕ) :
    (candidate (k + 15) : ℤ) - 21 * candidate (k + 12) + 50 * candidate (k + 9) +
      86 * candidate (k + 6) + 13 * candidate (k + 3) - candidate k = 160 := by
  have hm3 : Nat.fib (k + 3 + 1) % 2 = Nat.fib (k + 1) % 2 := fib_mod_two_add_three (k + 1)
  have hm6 : Nat.fib (k + 6 + 1) % 2 = Nat.fib (k + 1) % 2 := by
    rw [show k + 6 + 1 = (k + 3 + 1) + 3 by omega, fib_mod_two_add_three, hm3]
  have hm9 : Nat.fib (k + 9 + 1) % 2 = Nat.fib (k + 1) % 2 := by
    rw [show k + 9 + 1 = (k + 6 + 1) + 3 by omega, fib_mod_two_add_three, hm6]
  have hm12 : Nat.fib (k + 12 + 1) % 2 = Nat.fib (k + 1) % 2 := by
    rw [show k + 12 + 1 = (k + 9 + 1) + 3 by omega, fib_mod_two_add_three, hm9]
  have hm15 : Nat.fib (k + 15 + 1) % 2 = Nat.fib (k + 1) % 2 := by
    rw [show k + 15 + 1 = (k + 12 + 1) + 3 by omega, fib_mod_two_add_three, hm12]
  rcases Nat.mod_two_eq_zero_or_one (Nat.fib (k + 1)) with h0 | h1
  · have hmul : 4 * ((candidate (k + 15) : ℤ) - 21 * candidate (k + 12) + 50 * candidate (k + 9) +
        86 * candidate (k + 6) + 13 * candidate (k + 3) - candidate k) = 640 := by
      have c0 := four_mul_candidate_of_even h0
      have c3 := four_mul_candidate_of_even (hm3.trans h0)
      have c6 := four_mul_candidate_of_even (hm6.trans h0)
      have c9 := four_mul_candidate_of_even (hm9.trans h0)
      have c12 := four_mul_candidate_of_even (hm12.trans h0)
      have c15 := four_mul_candidate_of_even (hm15.trans h0)
      have hg := gAux_step3_rec (k + 1)
      have e3 : k + 3 + 1 = k + 1 + 3 := by omega
      have e6 : k + 6 + 1 = k + 1 + 6 := by omega
      have e9 : k + 9 + 1 = k + 1 + 9 := by omega
      have e12 : k + 12 + 1 = k + 1 + 12 := by omega
      have e15 : k + 15 + 1 = k + 1 + 15 := by omega
      rw [e3] at c3; rw [e6] at c6; rw [e9] at c9; rw [e12] at c12; rw [e15] at c15
      linarith
    linarith
  · have hmul : 4 * ((candidate (k + 15) : ℤ) - 21 * candidate (k + 12) + 50 * candidate (k + 9) +
        86 * candidate (k + 6) + 13 * candidate (k + 3) - candidate k) = 640 := by
      have c0 := four_mul_candidate_of_odd h1
      have c3 := four_mul_candidate_of_odd (hm3.trans h1)
      have c6 := four_mul_candidate_of_odd (hm6.trans h1)
      have c9 := four_mul_candidate_of_odd (hm9.trans h1)
      have c12 := four_mul_candidate_of_odd (hm12.trans h1)
      have c15 := four_mul_candidate_of_odd (hm15.trans h1)
      have hg := gAux_step3_rec k
      linarith
    linarith

private lemma sequence_recurrence (n : ℕ) (hn : 16 < n) :
    (sequence n : ℤ) = (sequence (n - 1) : ℤ) + 21 * sequence (n - 3) - 21 * sequence (n - 4) -
      50 * sequence (n - 6) + 50 * sequence (n - 7) - 86 * sequence (n - 9) +
      86 * sequence (n - 10) - 13 * sequence (n - 12) + 13 * sequence (n - 13) +
      sequence (n - 15) - sequence (n - 16) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 17 := ⟨n - 17, by omega⟩
  simp only [show k + 17 = (k + 16) + 1 by omega,
             show k + 17 - 1 = (k + 15) + 1 by omega,
             show k + 17 - 3 = (k + 13) + 1 by omega,
             show k + 17 - 4 = (k + 12) + 1 by omega,
             show k + 17 - 6 = (k + 10) + 1 by omega,
             show k + 17 - 7 = (k + 9) + 1 by omega,
             show k + 17 - 9 = (k + 7) + 1 by omega,
             show k + 17 - 10 = (k + 6) + 1 by omega,
             show k + 17 - 12 = (k + 4) + 1 by omega,
             show k + 17 - 13 = (k + 3) + 1 by omega,
             show k + 17 - 15 = (k + 1) + 1 by omega,
             show k + 17 - 16 = k + 1 by omega,
             sequence_eq_candidate]
  have h1 := candidate_step3_rec (k + 1)
  have h0 := candidate_step3_rec k
  simp only [show k + 1 + 15 = k + 16 by omega,
             show k + 1 + 12 = k + 13 by omega,
             show k + 1 + 9 = k + 10 by omega,
             show k + 1 + 6 = k + 7 by omega,
             show k + 1 + 3 = k + 4 by omega] at h1
  linarith

private lemma a_recurrence (n : ℕ) (hn : 16 < n) :
    (a n : ℤ) = a (n - 1) + 21 * a (n - 3) - 21 * a (n - 4) - 50 * a (n - 6)
      + 50 * a (n - 7) - 86 * a (n - 9) + 86 * a (n - 10) - 13 * a (n - 12)
      + 13 * a (n - 13) + a (n - 15) - a (n - 16) := by
  rw [a_eq_sequence (by omega), a_eq_sequence (by omega), a_eq_sequence (by omega),
      a_eq_sequence (by omega), a_eq_sequence (by omega), a_eq_sequence (by omega),
      a_eq_sequence (by omega), a_eq_sequence (by omega), a_eq_sequence (by omega),
      a_eq_sequence (by omega), a_eq_sequence (by omega), a_eq_sequence (by omega)]
  exact sequence_recurrence n hn

private lemma sequence_zero : sequence 0 = 0 := by simp [sequence]

private lemma sequence_init_vals :
    sequence 0 = 0 ∧ sequence 1 = 2 ∧ sequence 2 = 3 ∧ sequence 3 = 7 ∧
    sequence 4 = 7 ∧ sequence 5 = 13 ∧ sequence 6 = 58 ∧ sequence 7 = 58 ∧
    sequence 8 = 135 ∧ sequence 9 = 819 ∧ sequence 10 = 819 ∧ sequence 11 = 2081 ∧
    sequence 12 = 13834 ∧ sequence 13 = 13834 ∧ sequence 14 = 35955 ∧
    sequence 15 = 244647 ∧ sequence 16 = 244647 := by
  refine ⟨sequence_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sequence_eq_candidate]; decide)

private lemma coeff_C_mul_X_pow_mul (c : ℚ) (d n : ℕ) (S : ℚ⟦X⟧) :
    PowerSeries.coeff n (C c * (X ^ d * S)) = if d ≤ n then c * PowerSeries.coeff (n - d) S else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> ring

private lemma coeff_C_mul_X_pow (c : ℚ) (d n : ℕ) :
    PowerSeries.coeff n (C c * (X : ℚ⟦X⟧) ^ d) = if n = d then c else 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs <;> ring

private lemma generating_function :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - X) * (1 + X) * (1 - 3 * X + X ^ 2) * (1 - X + X ^ 2) * (1 - X - X ^ 2) *
          (1 + X + 2 * X ^ 2 - X ^ 3 + X ^ 4) * (1 + 3 * X + 8 * X ^ 2 + 3 * X ^ 3 + X ^ 4)) =
      (X * (2 + X + 4 * X ^ 2 - 42 * X ^ 3 - 15 * X ^ 4 - 39 * X ^ 5 + 100 * X ^ 6 + X ^ 7
        - 61 * X ^ 8 + 172 * X ^ 9 + 31 * X ^ 10 - 17 * X ^ 11 + 26 * X ^ 12 - 2 * X ^ 13
        + X ^ 14 - 2 * X ^ 15) : ℚ⟦X⟧) := by
  have hSeq : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
      PowerSeries.mk (fun n => (sequence n : ℚ)) := by
    ext n
    simp only [PowerSeries.coeff_mk]
    split_ifs with h
    · subst h; simp [sequence_zero]
    · rw [a_eq_sequence (by omega)]
  rw [hSeq]
  set S : ℚ⟦X⟧ := PowerSeries.mk (fun n => (sequence n : ℚ))
  have hLHS :
      S * ((1 - X) * (1 + X) * (1 - 3 * X + X ^ 2) * (1 - X + X ^ 2) * (1 - X - X ^ 2) *
        (1 + X + 2 * X ^ 2 - X ^ 3 + X ^ 4) * (1 + 3 * X + 8 * X ^ 2 + 3 * X ^ 3 + X ^ 4)) =
      C 1 * (X ^ 0 * S) + C (-1) * (X ^ 1 * S) + C (-21) * (X ^ 3 * S) + C 21 * (X ^ 4 * S) +
        C 50 * (X ^ 6 * S) + C (-50) * (X ^ 7 * S) + C 86 * (X ^ 9 * S) + C (-86) * (X ^ 10 * S) +
        C 13 * (X ^ 12 * S) + C (-13) * (X ^ 13 * S) + C (-1) * (X ^ 15 * S) + C 1 * (X ^ 16 * S) := by
    simp only [map_one, map_neg, map_ofNat]
    ring
  have hRHS :
      (X * (2 + X + 4 * X ^ 2 - 42 * X ^ 3 - 15 * X ^ 4 - 39 * X ^ 5 + 100 * X ^ 6 + X ^ 7 -
        61 * X ^ 8 + 172 * X ^ 9 + 31 * X ^ 10 - 17 * X ^ 11 + 26 * X ^ 12 - 2 * X ^ 13 +
        X ^ 14 - 2 * X ^ 15) : ℚ⟦X⟧) =
      C 2 * X ^ 1 + C 1 * X ^ 2 + C 4 * X ^ 3 + C (-42) * X ^ 4 + C (-15) * X ^ 5 +
        C (-39) * X ^ 6 + C 100 * X ^ 7 + C 1 * X ^ 8 + C (-61) * X ^ 9 + C 172 * X ^ 10 +
        C 31 * X ^ 11 + C (-17) * X ^ 12 + C 26 * X ^ 13 + C (-2) * X ^ 14 + C 1 * X ^ 15 +
        C (-2) * X ^ 16 := by
    simp only [map_one, map_neg, map_ofNat]
    ring
  rw [hLHS, hRHS]
  ext n
  simp only [map_add, coeff_C_mul_X_pow_mul, coeff_C_mul_X_pow, S, PowerSeries.coeff_mk]
  by_cases hn : 16 < n
  · have hrec : (sequence n : ℚ) = (sequence (n - 1) : ℚ) + 21 * sequence (n - 3) -
        21 * sequence (n - 4) - 50 * sequence (n - 6) + 50 * sequence (n - 7) -
        86 * sequence (n - 9) + 86 * sequence (n - 10) - 13 * sequence (n - 12) +
        13 * sequence (n - 13) + sequence (n - 15) - sequence (n - 16) := by
      exact_mod_cast sequence_recurrence n hn
    simp only [show 0 ≤ n by omega, show 1 ≤ n by omega, show 3 ≤ n by omega,
               show 4 ≤ n by omega, show 6 ≤ n by omega, show 7 ≤ n by omega,
               show 9 ≤ n by omega, show 10 ≤ n by omega, show 12 ≤ n by omega,
               show 13 ≤ n by omega, show 15 ≤ n by omega, show 16 ≤ n by omega,
               show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
               show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega,
               show n ≠ 7 by omega, show n ≠ 8 by omega, show n ≠ 9 by omega,
               show n ≠ 10 by omega, show n ≠ 11 by omega, show n ≠ 12 by omega,
               show n ≠ 13 by omega, show n ≠ 14 by omega, show n ≠ 15 by omega,
               show n ≠ 16 by omega, ↓reduceIte, Nat.sub_zero]
    linarith
  · have hv := sequence_init_vals
    match n with
    | 0 => simp [hv]
    | 1 => simp [hv]
    | 2 => simp [hv]; norm_num
    | 3 => simp [hv]; norm_num
    | 4 => simp [hv]; norm_num
    | 5 => simp [hv]; norm_num
    | 6 => simp [hv]; norm_num
    | 7 => simp [hv]; norm_num
    | 8 => simp [hv]; norm_num
    | 9 => simp [hv]; norm_num
    | 10 => simp [hv]; norm_num
    | 11 => simp [hv]; norm_num
    | 12 => simp [hv]; norm_num
    | 13 => simp [hv]; norm_num
    | 14 => simp [hv]; norm_num
    | 15 => simp [hv]; norm_num
    | 16 => simp [hv]
    | _ + 17 => omega

end OMA.S_oeis_a309666

theorem OMA.solution : type_of% @OMA.S_oeis_a309666.main := by
  exact ⟨OMA.S_oeis_a309666.generating_function, OMA.S_oeis_a309666.a_recurrence⟩
