import OMAStatements.S_oeis_a209554
import Mathlib

open OMA.S_oeis_a209554

theorem OMA.w0 (x y : ℕ) (hy : y < 2) :
    (Nat.digits 2 (2 * x + y)).sum = (Nat.digits 2 x).sum + y := by
  rcases Nat.eq_zero_or_pos (2 * x + y) with h | h
  · have hx : x = 0 := by omega
    have hy0 : y = 0 := by omega
    subst hx; subst hy0; simp
  · rw [Nat.digits_def' (by norm_num) h]
    have h1 : (2 * x + y) % 2 = y := by omega
    have h2 : (2 * x + y) / 2 = x := by omega
    rw [h1, h2, List.sum_cons]; omega

theorem OMA.w1 : ∀ (r u v : ℕ), v < 2 ^ r →
    (Nat.digits 2 (2 ^ r * u + v)).sum = (Nat.digits 2 u).sum + (Nat.digits 2 v).sum := by
  intro r
  induction r with
  | zero =>
    intro u v hv
    have hv0 : v = 0 := by simpa using hv
    subst hv0; simp
  | succ r ih =>
    intro u v hv
    have hv2 : v / 2 < 2 ^ r := by
      rw [pow_succ] at hv; omega
    have e0 : 2 ^ (r + 1) * u = 2 * (2 ^ r * u) := by ring
    have e1 : 2 ^ (r + 1) * u + v = 2 * (2 ^ r * u + v / 2) + v % 2 := by omega
    have e2 : v = 2 * (v / 2) + v % 2 := by omega
    have e3 := OMA.w0 (v / 2) (v % 2) (Nat.mod_lt _ (by norm_num))
    rw [← e2] at e3
    rw [e1, OMA.w0 _ _ (Nat.mod_lt _ (by norm_num)), ih u (v / 2) hv2, e3]
    omega

theorem OMA.hamming_split (r a b c d : ℕ) (hb : b < 2 ^ r) (hd : d < 2 ^ r) :
    hamming (2 ^ r * a + b) (2 ^ r * c + d) = hamming a c + hamming b d := by
  unfold hamming
  have hpos : 0 < 2 ^ r := by positivity
  have h1 : ((2 ^ r * a + b) ^^^ (2 ^ r * c + d)) / 2 ^ r = a ^^^ c := by
    rw [Nat.xor_div_two_pow, Nat.mul_add_div hpos, Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd]
    simp
  have h2 : ((2 ^ r * a + b) ^^^ (2 ^ r * c + d)) % 2 ^ r = b ^^^ d := by
    rw [Nat.xor_mod_two_pow, Nat.mul_add_mod, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd]
  have h3 := Nat.div_add_mod ((2 ^ r * a + b) ^^^ (2 ^ r * c + d)) (2 ^ r)
  rw [h1, h2] at h3
  rw [← h3]
  exact OMA.w1 r _ _ (Nat.xor_lt_two_pow hb hd)

theorem OMA.hamming_bit (a c b d : ℕ) (hb : b < 2) (hd : d < 2) :
    hamming (2 * a + b) (2 * c + d) = hamming a c + hamming b d := by
  have := OMA.hamming_split 1 a b c d (by simpa using hb) (by simpa using hd)
  simpa using this

theorem OMA.hamming_self (a : ℕ) : hamming a a = 0 := by
  simp [hamming]

theorem OMA.h01 : hamming 0 1 = 1 := by decide
theorem OMA.h10 : hamming 1 0 = 1 := by decide
theorem OMA.h11 : hamming 1 1 = 0 := by decide

theorem OMA.hamming_pred_pow : ∀ s : ℕ, hamming (2 ^ s - 1) (2 ^ s) = s + 1 := by
  intro s
  induction s with
  | zero => decide
  | succ s ih =>
    have hpos : 0 < 2 ^ s := by positivity
    have e1 : 2 ^ (s + 1) - 1 = 2 * (2 ^ s - 1) + 1 := by rw [pow_succ]; omega
    have e2 : 2 ^ (s + 1) = 2 * 2 ^ s + 0 := by rw [pow_succ]; omega
    rw [e1, e2, OMA.hamming_bit (2 ^ s - 1) (2 ^ s) 1 0 (by norm_num) (by norm_num), ih, OMA.h10]

theorem OMA.w_le : ∀ (e x : ℕ), x < 2 ^ e → (Nat.digits 2 x).sum ≤ e := by
  intro e
  induction e with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simpa using hx
    subst hx0; simp
  | succ e ih =>
    intro x hx
    have hx2 : x / 2 < 2 ^ e := by rw [pow_succ] at hx; omega
    have e2 : x = 2 * (x / 2) + x % 2 := by omega
    have e3 := OMA.w0 (x / 2) (x % 2) (Nat.mod_lt _ (by norm_num))
    rw [← e2] at e3
    have h1 := ih (x / 2) hx2
    have h2 : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    omega

theorem OMA.hamming_le (e b d : ℕ) (hb : b < 2 ^ e) (hd : d < 2 ^ e) : hamming b d ≤ e :=
  OMA.w_le e _ (Nat.xor_lt_two_pow hb hd)

theorem OMA.lemD : ∀ (r i x : ℕ), x < 2 ^ r → (Nat.digits 2 x).sum ≤ i → i ≤ r →
    x + 2 ^ (r - i) ≤ 2 ^ r := by
  intro r
  induction r with
  | zero =>
    intro i x hx _ hi
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    have hi0 : i = 0 := by omega
    subst hi0; simp
  | succ r ih =>
    intro i x hx hw hi
    have hx2 : x / 2 < 2 ^ r := by rw [pow_succ] at hx; omega
    have e2 : x = 2 * (x / 2) + x % 2 := by omega
    have e3 := OMA.w0 (x / 2) (x % 2) (Nat.mod_lt _ (by norm_num))
    rw [← e2] at e3
    have hc : x % 2 < 2 := Nat.mod_lt _ (by norm_num)
    rcases Nat.eq_or_lt_of_le hi with hi' | hi'
    · subst hi'
      simp only [Nat.sub_self, pow_zero]
      omega
    · have hi'' : i ≤ r := by omega
      rcases Nat.eq_zero_or_pos (x % 2) with hc0 | hc1
      · have h1 := ih i (x / 2) hx2 (by omega) hi''
        have e4 : 2 ^ (r + 1 - i) = 2 * 2 ^ (r - i) := by
          rw [show r + 1 - i = (r - i) + 1 by omega, pow_succ]; ring
        rw [e4, pow_succ (2:ℕ) r]
        omega
      · have hi1 : 1 ≤ i := by omega
        have h1 := ih (i - 1) (x / 2) hx2 (by omega) (by omega)
        have e4 : r - (i - 1) = r + 1 - i := by omega
        rw [e4] at h1
        have hp : 1 ≤ 2 ^ (r + 1 - i) := Nat.one_le_two_pow
        rw [pow_succ (2:ℕ) r]
        omega

theorem OMA.hamming_pos (a t : ℕ) (h : a ≠ t) : 1 ≤ hamming a t := by
  by_contra hcon
  have h0 : (Nat.digits 2 (a ^^^ t)).sum ≤ 0 := by
    have h00 : hamming a t = 0 := by omega
    unfold hamming at h00
    omega
  have hlt : a ^^^ t < 2 ^ (a ^^^ t) := Nat.lt_two_pow_self
  have h1 := OMA.lemD (a ^^^ t) 0 (a ^^^ t) hlt h0 (Nat.zero_le _)
  rw [Nat.sub_zero] at h1
  have hz : a ^^^ t = 0 := by omega
  exact h (Nat.eq_of_xor_eq_zero hz)

theorem OMA.lemE : ∀ (r i b : ℕ), b + 2 ^ i < 2 ^ r →
    ∃ b', b < b' ∧ b' < 2 ^ r ∧ hamming b b' = i + 1 := by
  intro r
  induction r with
  | zero =>
    intro i b h
    exfalso
    have hp : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    rw [pow_zero] at h
    omega
  | succ r ih =>
    intro i b h
    obtain ⟨b1, c, hc, rfl⟩ : ∃ b1 c, c < 2 ∧ b = 2 * b1 + c :=
      ⟨b / 2, b % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [pow_succ (2:ℕ) r] at h
    rcases i with _ | i
    · rw [pow_zero] at h
      interval_cases c
      · refine ⟨2 * b1 + 1, by omega, by rw [pow_succ (2:ℕ) r]; omega, ?_⟩
        rw [OMA.hamming_bit b1 b1 0 1 (by norm_num) (by norm_num), OMA.hamming_self, OMA.h01]
      · have h' : b1 + 2 ^ 0 < 2 ^ r := by rw [pow_zero]; omega
        obtain ⟨b1', h1, h2, h3⟩ := ih 0 b1 h'
        refine ⟨2 * b1' + 1, by omega, by rw [pow_succ (2:ℕ) r]; omega, ?_⟩
        rw [OMA.hamming_bit b1 b1' 1 1 (by norm_num) (by norm_num), h3, OMA.h11]
    · have h' : b1 + 2 ^ i < 2 ^ r := by rw [pow_succ (2:ℕ) i] at h; omega
      obtain ⟨b1', h1, h2, h3⟩ := ih i b1 h'
      refine ⟨2 * b1' + (1 - c), by omega, by rw [pow_succ (2:ℕ) r]; omega, ?_⟩
      have hcc : hamming c (1 - c) = 1 := by interval_cases c <;> decide
      rw [OMA.hamming_bit b1 b1' c (1 - c) hc (by omega), h3, hcc]

theorem OMA.solution : type_of% @OMA.S_oeis_a209554.main := by
  intro k hk n hodd hn
  constructor
  · -- S k n implies the congruence
    intro hS
    unfold OMA.S_oeis_a209554.S at hS
    obtain ⟨q, rfl⟩ := hodd
    rcases Nat.even_or_odd q with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have hu : u ≠ 0 := by omega
      obtain ⟨p0, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hu
      obtain ⟨v, rfl⟩ := ho
      by_cases hp : 2 * k - 1 ≤ p0 + 2
      · refine ⟨2 ^ (p0 + 2 - (2 * k - 1)) * (2 * v + 1), ?_⟩
        have hpw : 2 ^ (2 * k - 1) * 2 ^ (p0 + 2 - (2 * k - 1)) = 4 * 2 ^ p0 := by
          rw [← pow_add, show 2 * k - 1 + (p0 + 2 - (2 * k - 1)) = p0 + 2 by omega, pow_add]; ring
        have key : 2 ^ (2 * k - 1) * (2 ^ (p0 + 2 - (2 * k - 1)) * (2 * v + 1))
            = 4 * 2 ^ p0 * (2 * v + 1) := by
          rw [← mul_assoc, hpw]
        rw [key]; ring
      · exfalso
        obtain ⟨e, s, hes, he1, hle, hsk⟩ :
            ∃ e s, e + s = p0 + 2 ∧ 1 ≤ e ∧ e ≤ s ∧ s + 1 ≤ k :=
          ⟨(p0 + 2) / 2, p0 + 2 - (p0 + 2) / 2, by omega, by omega, by omega, by omega⟩
        obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ (s + 1) * v + (2 ^ s - 1) := ⟨_, rfl⟩
        have hspos : 0 < 2 ^ s := by positivity
        have hA1 : A + 1 = 2 ^ (s + 1) * v + 2 ^ s := by omega
        have hepos : 0 < 2 ^ e := by positivity
        have h1e : 1 < 2 ^ e := Nat.one_lt_two_pow (by omega)
        have hAA : hamming A (A + 1) = s + 1 := by
          rw [hA1, hA, OMA.hamming_split (s + 1) v (2 ^ s - 1) v (2 ^ s)
            (by rw [pow_succ]; omega) (by rw [pow_succ]; omega), OMA.hamming_self,
            OMA.hamming_pred_pow]
          omega
        have hmn : hamming (2 ^ e * A + 1) (2 ^ e * (A + 1) + 1) = s + 1 := by
          rw [OMA.hamming_split e A 1 (A + 1) 1 h1e h1e, hAA, OMA.h11]
        have hpow : 2 ^ e * 2 ^ s = 4 * 2 ^ p0 := by
          rw [← pow_add, hes, pow_add]; ring
        have h8 : 2 ^ e * (2 ^ (s + 1) * v + 2 ^ s) = (2 ^ e * 2 ^ s) * (2 * v + 1) := by ring
        have hn_eq : 2 * (2 ^ p0 * (2 * v + 1) + 2 ^ p0 * (2 * v + 1)) + 1
            = 2 ^ e * (A + 1) + 1 := by
          rw [hA1, h8, hpow]; ring
        rw [hn_eq] at hS
        have h7 : 2 ^ e * (A + 1) = 2 ^ e * A + 2 ^ e := by ring
        obtain ⟨h, hh1, hh2, hh3⟩ := hS (2 ^ e * A + 1) (by omega) (by omega) (by omega)
        rw [hmn] at hh3
        have hdm := Nat.div_add_mod h (2 ^ e)
        have hc' : h % 2 ^ e < 2 ^ e := Nat.mod_lt _ hepos
        generalize h / 2 ^ e = a' at hdm
        generalize h % 2 ^ e = c' at hdm hc'
        subst hdm
        have hAa : A ≤ a' := by
          by_contra hcon
          have h6 : 2 ^ e * (a' + 1) ≤ 2 ^ e * A := Nat.mul_le_mul_left _ (by omega)
          rw [mul_add, mul_one] at h6
          omega
        have haA : a' ≤ A + 1 := by
          by_contra hcon
          have h6 : 2 ^ e * (A + 2) ≤ 2 ^ e * a' := Nat.mul_le_mul_left _ (by omega)
          rw [mul_add] at h6
          omega
        rcases (by omega : a' = A ∨ a' = A + 1) with rfl | rfl
        · rw [OMA.hamming_split e a' 1 a' c' h1e hc', OMA.hamming_self] at hh3
          have hle2 := OMA.hamming_le e 1 c' h1e hc'
          omega
        · have hc0 : c' = 0 := by omega
          subst hc0
          rw [OMA.hamming_split e A 1 (A + 1) 0 h1e hepos, hAA, OMA.h10] at hh3
          omega
    · exfalso
      have e_n : 2 * (2 * u + 1) + 1 = 2 ^ 2 * u + 3 := by ring
      rw [e_n] at hS
      have h_mn : hamming (2 ^ 2 * u + 0) (2 ^ 2 * u + 3) = 2 := by
        rw [OMA.hamming_split 2 u 0 u 3 (by norm_num) (by norm_num), OMA.hamming_self]
        decide
      obtain ⟨h, hh1, hh2, hh3⟩ := hS (2 ^ 2 * u + 0) (by omega) (by omega) (by omega)
      rw [h_mn] at hh3
      have hh : h = 2 ^ 2 * u + 1 ∨ h = 2 ^ 2 * u + 2 := by omega
      rcases hh with rfl | rfl
      · rw [OMA.hamming_split 2 u 0 u 1 (by norm_num) (by norm_num), OMA.hamming_self] at hh3
        revert hh3; decide
      · rw [OMA.hamming_split 2 u 0 u 2 (by norm_num) (by norm_num), OMA.hamming_self] at hh3
        revert hh3; decide
  · -- the congruence implies S k n
    rintro ⟨t, rfl⟩
    unfold OMA.S_oeis_a209554.S
    intro m hm h2 hkk
    have hM1 : 1 < 2 ^ (2 * k - 1) := Nat.one_lt_two_pow (by omega)
    have hMpos : 0 < 2 ^ (2 * k - 1) := by positivity
    obtain ⟨a, b, hb, rfl⟩ : ∃ a b, b < 2 ^ (2 * k - 1) ∧ m = 2 ^ (2 * k - 1) * a + b :=
      ⟨m / 2 ^ (2 * k - 1), m % 2 ^ (2 * k - 1), Nat.mod_lt _ hMpos,
        (Nat.div_add_mod m _).symm⟩
    rw [OMA.hamming_split (2 * k - 1) a b t 1 hb hM1] at h2 hkk ⊢
    have hat : a < t := by
      by_contra hcon
      have hta : t ≤ a := by omega
      have h3 : 2 ^ (2 * k - 1) * t ≤ 2 ^ (2 * k - 1) * a := Nat.mul_le_mul_left _ hta
      have hb0 : b = 0 := by omega
      have h4 : 2 ^ (2 * k - 1) * a ≤ 2 ^ (2 * k - 1) * t := by omega
      have h5 := Nat.le_of_mul_le_mul_left h4 hMpos
      have hat' : a = t := by omega
      subst hat'; subst hb0
      rw [OMA.hamming_self, OMA.h01] at h2
      omega
    have hpos := OMA.hamming_pos a t (by omega)
    obtain ⟨i, hi⟩ : ∃ i, hamming a t + hamming b 1 = i + 1 :=
      ⟨hamming a t + hamming b 1 - 1, by omega⟩
    rw [hi] at h2 hkk ⊢
    obtain ⟨b1, c, hc, rfl⟩ : ∃ b1 c, c < 2 ∧ b = 2 * b1 + c :=
      ⟨b / 2, b % 2, Nat.mod_lt _ (by norm_num), by omega⟩
    have hbit : hamming (2 * b1 + c) 1 = hamming b1 0 + hamming c 1 :=
      OMA.hamming_bit b1 0 c 1 hc (by norm_num)
    have hb10 : hamming b1 0 = (Nat.digits 2 b1).sum := by simp [hamming]
    have hw : (Nat.digits 2 b1).sum ≤ i := by omega
    have e : 2 ^ (2 * k - 1) = 2 * 2 ^ (2 * k - 2) := by
      rw [show 2 * k - 1 = (2 * k - 2) + 1 by omega, pow_succ]; ring
    have hb1lt : b1 < 2 ^ (2 * k - 2) := by omega
    have hD := OMA.lemD (2 * k - 2) i b1 hb1lt hw (by omega)
    have hP : 2 ^ i ≤ 2 ^ (2 * k - 2 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hQ : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_one] at hQ
    have hlt : 2 * b1 + c + 2 ^ i < 2 ^ (2 * k - 1) := by omega
    obtain ⟨b', hb'1, hb'2, hb'3⟩ := OMA.lemE (2 * k - 1) i (2 * b1 + c) hlt
    have h5 : 2 ^ (2 * k - 1) * (a + 1) ≤ 2 ^ (2 * k - 1) * t :=
      Nat.mul_le_mul_left _ (by omega)
    rw [mul_add, mul_one] at h5
    refine ⟨2 ^ (2 * k - 1) * a + b', by omega, by omega, ?_⟩
    rw [OMA.hamming_split (2 * k - 1) a (2 * b1 + c) a b' hb hb'2, OMA.hamming_self, hb'3]
    omega
