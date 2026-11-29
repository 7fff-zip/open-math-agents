import OMAStatements.S_oeis_a353010

open Finset Nat OMA.S_oeis_a353010

namespace A353010Proof

variable {p : ℕ}

private abbrev facVal (p n : ℕ) := padicValNat p n.factorial
private abbrev rowVal (p n : ℕ) := padicValNat p (binomProd n)
private abbrev digitSum (p n : ℕ) := (p.digits n).sum
private abbrev facSum (p n : ℕ) := ∑ k ∈ range n, facVal p k


private lemma prod_ne_zero (n : ℕ) : binomProd n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k hk => Nat.choose_ne_zero (by simpa using hk)

variable [hp : Fact p.Prime]

private lemma factorial_step (a b : ℕ) (hb : b < p) :
    facVal p (p * a + b) = facVal p a + a := by
  unfold facVal
  rw [padicValNat_factorial_mul_add a hb, padicValNat_factorial_mul]

-- Sum the factorial identity for each entry and reflect the complementary indices.
private lemma product_balance (n : ℕ) :
    rowVal p n + 2 * facSum p (n + 1) = (n + 1) * facVal p n := by
  have h (k : ℕ) (hk : k ∈ range (n + 1)) :
      padicValNat p (n.choose k) + (facVal p k + facVal p (n - k)) = facVal p n := by
    have hkn : k ≤ n := by simpa using hk
    have he := congrArg (padicValNat p) (Nat.choose_mul_factorial_mul_factorial hkn)
    rw [padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero hkn) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), padicValNat.mul (Nat.choose_ne_zero hkn)
      (Nat.factorial_ne_zero _)] at he
    simpa only [add_assoc] using he
  have hs := Finset.sum_congr rfl h
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have href : (∑ k ∈ range (n + 1), facVal p (n - k)) = facSum p (n + 1) := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (facVal p : ℕ → ℕ) (n + 1)
  change (∑ k ∈ range (n + 1), padicValNat p (n.choose k)) +
    (facSum p (n + 1) + (∑ k ∈ range (n + 1), facVal p (n - k))) = (n + 1) * facVal p n at hs
  rw [href] at hs
  have hv : rowVal p n = ∑ k ∈ range (n + 1), padicValNat p (n.choose k) := by
    change padicValNat p (∏ k ∈ range (n + 1), n.choose k) = _
    rw [← Nat.factorization_def _ hp.out, Nat.factorization_prod]
    · simp [Nat.factorization_def, hp.out, Finset.sum_apply']
    · exact fun k hk => Nat.choose_ne_zero (by simpa using hk)
  omega

omit hp in
private lemma fac_sum_succ (a : ℕ) : facSum p (a + 1) = facSum p a + facVal p a :=
  Finset.sum_range_succ _ _

private lemma sum_tail (a b : ℕ) (hb : b ≤ p) :
    facSum p (p * a + b) = facSum p (p * a) + b * (facVal p a + a) := by
  induction b with
  | zero => simp [facSum]
  | succ b ih =>
    rw [show p * a + (b + 1) = (p * a + b) + 1 by omega,
      fac_sum_succ, ih (by omega), factorial_step a b (by omega)]
    ring

private lemma sum_blocks (a : ℕ) :
    facSum p (p * a) = p * (facSum p a + ∑ k ∈ range a, k) := by
  induction a with
  | zero => simp [facSum]
  | succ a ih =>
    rw [Nat.mul_succ, sum_tail a p le_rfl, ih, fac_sum_succ, sum_range_succ]
    ring

-- Group the factorial valuations into blocks of length p.
private lemma product_step (a b : ℕ) (hb : b < p) :
    rowVal p (p * a + b) = p * rowVal p a + (p - 1 - b) * (facVal p a + a) := by
  have h := product_balance (p := p) (p * a + b)
  have ha := product_balance (p := p) a
  rw [factorial_step a b hb, Nat.add_assoc, sum_tail a (b + 1) (by omega),
    sum_blocks a] at h
  rw [fac_sum_succ] at ha
  have ht : (∑ k ∈ range a, k) * 2 + a = a * a := by
    rw [Finset.sum_range_id_mul_two]
    cases a <;> simp [Nat.mul_add]
  have hc : p - 1 - b + (b + 1) = p := by omega
  nlinarith [congrArg (p * ·) ha, congrArg (p * ·) ht,
    congrArg (· * (facVal p a + a)) hc]


private lemma digit_balance (n : ℕ) : (p - 1) * facVal p n + digitSum p n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := p) n
  have hd : digitSum p n ≤ n := Nat.digit_sum_le p n
  change (p - 1) * facVal p n = n - digitSum p n at h
  omega

private lemma digit_pos {n : ℕ} (hn : n ≠ 0) : 0 < digitSum p n := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn
  change (p - 1) * facVal p n < n at h
  have := digit_balance (p := p) n
  omega

private lemma digit_step (a b : ℕ) (hb : b < p) :
    digitSum p (p * a + b) = digitSum p a + b := by
  have h := digit_balance (p := p) (p * a + b)
  rw [factorial_step a b hb] at h
  have ha := digit_balance (p := p) a
  have hp1 := hp.out.one_lt
  have hh : (p - 1) + 1 = p := by omega
  nlinarith [congrArg (· * a) hh]

private lemma positive_row (n : ℕ) : 0 < rowVal p n → digitSum p n ≤ (p - 1) * rowVal p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hv
    let a := n / p
    let b := n % p
    have hab : p * a + b = n := Nat.div_add_mod n p
    have hb : b < p := Nat.mod_lt _ hp.out.pos
    have hp1 := hp.out.one_lt
    have ha0 : a ≠ 0 := by
      intro ha
      rw [← hab, product_step a b hb, ha] at hv
      simp [rowVal, facVal, binomProd] at hv
    have hn : n ≠ 0 := by
      intro hn
      simp [a, hn] at ha0
    have ha : a < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1
    rw [← hab, digit_step a b hb, product_step a b hb]
    by_cases h : rowVal p a = 0
    · have hc : 1 ≤ p - 1 - b := by
        rw [← hab, product_step a b hb, h, mul_zero, zero_add] at hv
        exact Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul (Nat.ne_of_gt hv))
      have hd : digitSum p a ≤ a := Nat.digit_sum_le p a
      have hb' : b ≤ p - 2 := by omega
      have hx : a + b ≤ (p - 1) * a := by
        have hz : p - 2 + 1 = p - 1 := by omega
        nlinarith [congrArg (· * a) hz, Nat.le_mul_of_pos_right (p - 2) (Nat.pos_of_ne_zero ha0)]
      simp only [h, mul_zero, zero_add]
      exact (Nat.add_le_add_right hd b).trans (hx.trans
        (Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul hc (Nat.le_add_left a (facVal p a)))))
    · have hi := ih a ha (Nat.pos_of_ne_zero h)
      have hd := digit_pos (p := p) ha0
      have hx : digitSum p a + b ≤ p * digitSum p a := by
        have hz : p - 1 + 1 = p := by omega
        nlinarith [congrArg (· * digitSum p a) hz,
          Nat.le_mul_of_pos_right (p - 1) hd]
      calc
        _ ≤ p * digitSum p a := hx
        _ ≤ p * ((p - 1) * rowVal p a) := Nat.mul_le_mul_left _ hi
        _ = (p - 1) * (p * rowVal p a) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right ..)


private lemma multiple_step (a : ℕ) : rowVal p (p * a) + digitSum p a = p * (rowVal p a + a) := by
  have h := product_step (p := p) a 0 hp.out.pos
  rw [add_zero, Nat.sub_zero] at h
  have hd := digit_balance (p := p) a
  have hc : p - 1 + 1 = p := by have := hp.out.one_lt; omega
  nlinarith [congrArg (· * a) hc]

private lemma digit_power (e t : ℕ) : digitSum p (p ^ e * t) = digitSum p t := by
  induction e with
  | zero => simp
  | succ i hi =>
    rw [_root_.pow_succ', mul_assoc, ← Nat.add_zero (p * (p ^ i * t)),
      digit_step _ 0 hp.out.pos, add_zero, hi]

-- Track the change in the row valuation when trailing zero digits are appended.
private lemma power_balance (e t : ℕ) :
    (p - 1) * rowVal p (p ^ e * t) + p ^ e * digitSum p t =
      (p - 1) * (e * (p ^ e * t) + p ^ e * rowVal p t) + digitSum p t := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hp1 := hp.out.one_lt
    have hc : p - 1 + 1 = p := by omega
    have hd := digit_power (p := p) e t
    have h := multiple_step (p := p) (p ^ e * t)
    rw [hd] at h
    rw [_root_.pow_succ', mul_assoc]
    nlinarith [congrArg ((p - 1) * ·) h, congrArg (p * ·) ih,
      congrArg (· * digitSum p t) hc]

private lemma power_bound (e : ℕ) : (p - 1) * e + 1 ≤ p ^ e := by
  have hp1 := hp.out.one_lt
  have hc : p - 1 + 1 = p := by omega
  induction e with
  | zero => simp
  | succ e ih =>
    rw [_root_.pow_succ']
    have h := Nat.mul_le_mul_left p ih
    have he := Nat.mul_le_mul_right ((p - 1) * e) (show 1 ≤ p by omega)
    nlinarith

private lemma power_bound_strict {e : ℕ} (he : 1 < e) : (p - 1) * e + 1 < p ^ e := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  have hp1 := hp.out.one_lt
  have hc : p - 1 + 1 = p := by omega
  have hb := Nat.mul_le_mul_left p (power_bound (p := p) i)
  have hi := Nat.mul_pos (show 0 < p - 1 by omega) (show 0 < i by omega)
  have hh := Nat.mul_lt_mul_of_pos_right hp1 hi
  rw [_root_.pow_succ']
  nlinarith

private lemma digit_gt_one {t : ℕ} (ht : 1 < t) (hnd : ¬ p ∣ t) : 1 < digitSum p t := by
  have hb0 : t % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hb := Nat.mod_lt t hp.out.pos
  have h := digit_step (t / p) (t % p) hb
  rw [Nat.div_add_mod] at h
  by_cases ha : t / p = 0
  · have hh := Nat.div_add_mod t p
    rw [ha, mul_zero, zero_add] at hh
    rw [ha] at h
    simp [digitSum] at h
    change digitSum p t = t % p at h
    omega
  · have hh := digit_pos (p := p) ha
    omega

private lemma valuation_upgrade {n : ℕ} (hn : n ≠ 0) (hnp : ¬ n.Prime)
    (h : (n - 1) * padicValNat p n ≤ rowVal p n) : n * padicValNat p n ≤ rowVal p n := by
  let e := padicValNat p n
  change (n - 1) * e ≤ rowVal p n at h
  change n * e ≤ rowVal p n
  by_cases he : e = 0
  · simp [he]
  obtain ⟨t, ht⟩ : p ^ e ∣ n := pow_padicValNat_dvd
  have ht0 : t ≠ 0 := by
    intro ht0
    simp [ht0] at ht
    exact hn ht
  have hnd : ¬ p ∣ t := by
    have hv := congrArg (padicValNat p) ht
    rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) ht0, padicValNat.prime_pow] at hv
    change e = e + padicValNat p t at hv
    intro hd
    have := one_le_padicValNat_of_dvd ht0 hd
    omega
  have hb := power_balance (p := p) e t
  rw [← ht] at hb
  have hp0 : 0 < p - 1 := by have := hp.out.one_lt; omega
  by_cases hv : rowVal p t = 0
  · rw [hv, mul_zero, add_zero] at hb
    have hd := digit_pos (p := p) ht0
    have hgap : ((p - 1) * e + 1) * digitSum p t ≤ p ^ e * digitSum p t :=
      Nat.mul_le_mul_right _ (power_bound (p := p) e)
    have hgap' : (p - 1) * e + digitSum p t < p ^ e * digitSum p t := by
      by_cases he1 : e = 1
      · have ht1 : t ≠ 1 := by
          intro ht1
          apply hnp
          rw [ht, he1, ht1, pow_one, mul_one]
          exact hp.out
        have hd' := digit_gt_one (p := p) (show 1 < t by omega) hnd
        have hh := Nat.mul_lt_mul_of_pos_left hd' (Nat.mul_pos hp0 (Nat.pos_of_ne_zero he))
        nlinarith
      · have hh := Nat.mul_lt_mul_of_pos_right
          (power_bound_strict (p := p) (show 1 < e by omega)) hd
        have hle := Nat.mul_le_mul_left ((p - 1) * e) (show 1 ≤ digitSum p t by omega)
        nlinarith
    have hh := Nat.mul_le_mul_left (p - 1) h
    have hn' : n - 1 + 1 = n := by omega
    exfalso
    nlinarith [congrArg (fun x => (p - 1) * e * x) hn']
  · have hd := positive_row (p := p) t (Nat.pos_of_ne_zero hv)
    have hh := Nat.mul_le_mul_left (p ^ e) hd
    apply Nat.le_of_mul_le_mul_left (c := p - 1) ?_ hp0
    have hb' : (p - 1) * rowVal p n + p ^ e * digitSum p t =
        (p - 1) * (n * e) + p ^ e * ((p - 1) * rowVal p t) + digitSum p t := by
      rw [hb]
      ring
    omega

private lemma upgrade (n : ℕ) (h : InA276710 n) : n ^ n ∣ binomProd n := by
  obtain ⟨hn, hnp, hd⟩ := h
  have hn0 : n ≠ 0 := by omega
  have hlo := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hn0) (prod_ne_zero n)).mpr hd
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hn0) (prod_ne_zero n)).mp
  intro p
  have hp' := hlo p
  rw [Nat.factorization_pow] at hp' ⊢
  change (n - 1) * n.factorization p ≤ (binomProd n).factorization p at hp'
  change n * n.factorization p ≤ (binomProd n).factorization p
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at hp' ⊢
    exact valuation_upgrade hn0 hnp hp'
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end A353010Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a353010.main := A353010Proof.upgrade
