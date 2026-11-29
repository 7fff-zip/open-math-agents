import OMAStatements.S_oeis_a058814
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases


namespace DividingFactDigits.Blocks

private theorem ascUpper (a b k : ℕ) (h : a + k ≤ b+1) : a.ascFactorial k ≤ b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.pow_succ, Nat.mul_comm (b^k) b]
    exact Nat.mul_le_mul (by omega) (ih (by omega))

private theorem ascLower (a b : ℕ) (h : b ≤ a) (k : ℕ) : b^k ≤ a.ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, Nat.pow_succ, Nat.mul_comm (b^k) b]
    exact Nat.mul_le_mul (by omega) ih

private theorem blockBase (n : ℕ) :
    10^(n+1) * (n+1).factorial = (10^n * n.factorial) * (10*(n+1)) := by
  rw [Nat.pow_succ, Nat.factorial_succ]
  ac_rfl

theorem blockUpper (n : ℕ) : (10*n).factorial ≤ (10^n * n.factorial)^10 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [blockBase, Nat.mul_pow, show 10*(n+1) = 10*n+10 by omega, ← Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul ih (ascUpper _ _ _ (by omega))

theorem blockLower (n : ℕ) : (9:ℕ).factorial * (10^n * n.factorial)^10 ≤ (10*n+9).factorial := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [blockBase, Nat.mul_pow, ← Nat.mul_assoc,
      show 10*(n+1)+9 = (10*n+9)+10 by omega, ← Nat.factorial_mul_ascFactorial]
    exact Nat.mul_le_mul ih (ascLower _ _ (by omega) _)

end DividingFactDigits.Blocks



namespace DividingFactDigits

open OMA.S_oeis_a058814

def p (r : ℕ) : ℕ := 10^(r+1)
def q (r : ℕ) : ℚ := p r
def lower (r : ℕ) : ℕ := 22*10^r
def upper (r : ℕ) : ℕ := 31*10^r-1

def ratio (r n : ℕ) : ℚ := (n.factorial : ℚ)/q r ^ n

theorem scale_pos (r : ℕ) : 0 < 10^r := by positivity

theorem p_eq (r : ℕ) : p r = 10*10^r := by
  rw [p,pow_succ,mul_comm]

theorem q_eq (r : ℕ) : q r = 10^(r+1) := by simp [q,p]

theorem q_pos (r : ℕ) : 0 < q r := by rw [q_eq]; positivity

theorem q_succ (r : ℕ) : q (r+1) = 10*q r := by
  rw [q_eq,q_eq,pow_succ]
  ring

theorem lower_succ (r : ℕ) : lower (r+1) = 10*lower r := by
  unfold lower
  rw [pow_succ]
  ring

theorem upper_succ (r : ℕ) : upper (r+1) = 10*upper r+9 := by
  unfold upper
  rw [pow_succ]
  have h := scale_pos r
  omega

theorem p_ge_ten (r : ℕ) : 10 ≤ p r := by
  rw [p_eq]
  have := scale_pos r
  omega

theorem p_le_lower (r : ℕ) : p r ≤ lower r := by
  rw [p_eq,lower]
  omega

theorem upper_ge_lower (r : ℕ) : lower r ≤ upper r := by
  unfold lower upper
  have := scale_pos r
  omega

theorem upper_scaled (r : ℕ) : (upper r : ℚ) ≤ (31/10) * q r := by
  have h : upper r ≤ 31*10^r := Nat.sub_le _ _
  rw [q,p_eq,Nat.cast_mul,Nat.cast_pow]
  have h' : (upper r : ℚ) ≤ 31*(10:ℚ)^r := by exact_mod_cast h
  linarith

theorem lower_scaled (r : ℕ) : (22/10 : ℚ) * q r = lower r := by
  rw [q,p_eq,lower]
  push_cast
  ring

theorem ratio_pos (r n : ℕ) : 0 < ratio r n :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos (q_pos _) _)

theorem ratio_succ (r n : ℕ) :
    ratio r (n+1) = ((n:ℚ)+1)/q r * ratio r n := by
  unfold ratio
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

theorem nondec {r a b : ℕ} (ha : p r ≤ a) (hab : a ≤ b) :
    ratio r a ≤ ratio r b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      apply ih.trans
      rw [ratio_succ]
      apply le_mul_of_one_le_left (ratio_pos r b).le
      apply (one_le_div₀ (q_pos r)).2
      have h : p r ≤ b+1 := by omega
      unfold q
      exact_mod_cast h

theorem noninc {r a b : ℕ} (hab : a ≤ b) (hb : b ≤ p r) :
    ratio r b ≤ ratio r a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      apply le_trans _ (ih (by omega))
      rw [ratio_succ]
      apply mul_le_of_le_one_left (ratio_pos r b).le
      apply (div_le_one₀ (q_pos r)).2
      unfold q
      exact_mod_cast hb

theorem isTerm_iff (r n : ℕ) (hn : 0 < n) :
    hasQuotient (r+1) n ↔ (1/10 : ℚ) ≤ ratio r n ∧ ratio r n < 1 := by
  let m := (r+1)*n
  have hm : 0 < (m) := Nat.mul_pos (by omega) hn
  have hcUpper : digitCount n ≤ m ↔ n.factorial < 10^m :=
    Nat.digits_length_le_iff (by decide) _
  have hcLower : m-1 < digitCount n ↔ 10^(m-1) ≤ n.factorial :=
    Nat.lt_digits_length_iff (by decide) _
  have hp : (10:ℚ)^m = 10*10^(m-1) := by
    calc
      _ = (10:ℚ)^((m-1)+1) := by congr 1; omega
      _ = _ := by rw [pow_succ,mul_comm]
  have hR : ratio r n = (n.factorial:ℚ) / 10^m := by
    rw [ratio,q_eq,← pow_mul]
  rw [hR]
  have hd : 0 < (10:ℚ)^m := by positivity
  rw [le_div_iff₀ hd, div_lt_one₀ hd]
  have hleft : (1/10:ℚ)*10^m = 10^(m-1) := by rw [hp]; ring
  rw [hleft]
  change (0 < n ∧ digitCount n = m) ↔ _
  rw [and_iff_right hn,show digitCount n = m ↔ m-1 < digitCount n ∧ digitCount n ≤ m by omega,
    hcLower,hcUpper]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

section BlockBounds

variable (blockUpper : ∀ n : ℕ, (10*n).factorial ≤ (10^n*n.factorial)^10)
variable (blockLower : ∀ n : ℕ, (9:ℕ).factorial * (10^n*n.factorial)^10 ≤ (10*n+9).factorial)

include blockUpper in
theorem ratio_scale_down (r n : ℕ) :
    ratio (r+1) (10*n) ≤ (ratio r n)^10 := by
  have h : ((10*n).factorial : ℚ) ≤ ((10:ℚ)^n*(n.factorial:ℚ))^10 := by
    exact_mod_cast blockUpper n
  calc
    _ ≤ ((10:ℚ)^n*(n.factorial:ℚ))^10 / q (r+1) ^ (10*n) :=
      div_le_div_of_nonneg_right h (pow_pos (q_pos _) _).le
    _ = _ := by
      have hden : q (r+1) ^ (10*n) = (((10:ℚ)^n)*(q r)^n)^10 := by
        rw [show 10*n=n*10 by omega,pow_mul,q_succ,mul_pow]
      rw [hden,← div_pow]
      congr 1
      unfold ratio
      field_simp [ne_of_gt (q_pos r)]

include blockLower in
theorem ratio_scale_up (r n : ℕ) :
    ((9:ℕ).factorial:ℚ) * (ratio r n)^10 / q (r+1)^9 ≤ ratio (r+1) (10*n+9) := by
  have h : ((9:ℕ).factorial:ℚ) * ((10:ℚ)^n*(n.factorial:ℚ))^10 ≤
      ((10*n+9).factorial : ℚ) := by exact_mod_cast blockLower n
  calc
    _ = ((9:ℕ).factorial:ℚ) * ((10:ℚ)^n*(n.factorial:ℚ))^10 / q (r+1)^(10*n+9) := by
      have hden : q (r+1) ^ (10*n) = (((10:ℚ)^n)*(q r)^n)^10 := by
        rw [show 10*n=n*10 by omega,pow_mul,q_succ,mul_pow]
      rw [ratio,div_pow,pow_add,hden]
      simp only [mul_pow]
      field_simp [ne_of_gt (q_pos r)]
    _ ≤ _ := div_le_div_of_nonneg_right h (pow_pos (q_pos _) _).le

include blockUpper in
theorem lower_cert (r : ℕ) : ratio r (lower r) < (1/2 : ℚ) := by
  induction r with
  | zero => norm_num [ratio, lower, q,p,Nat.factorial]
  | succ r ih =>
      rw [lower_succ]
      refine (ratio_scale_down blockUpper r _).trans_lt ?_
      have hh := pow_lt_pow_left₀ ih (ratio_pos r (lower r)).le (by decide : 10 ≠ 0)
      exact hh.trans (by norm_num)

include blockUpper in
theorem lower_cert_succ (r : ℕ) : ratio (r+1) (lower (r+1)) < (1/10 : ℚ) := by
  rw [lower_succ]
  refine (ratio_scale_down blockUpper r _).trans_lt ?_
  have hv := pow_lt_pow_left₀ (lower_cert blockUpper r) (ratio_pos r (lower r)).le
    (by decide : 10 ≠ 0)
  exact hv.trans (by norm_num)

include blockLower in
theorem upper_cert (r : ℕ) : (10:ℚ)^(r+2) ≤ ratio r (upper r) := by
  induction r with
  | zero => norm_num [ratio, upper,q,p,Nat.factorial]
  | succ r ih =>
      rw [upper_succ]
      have hh : q (r+1)^10 ≤ (ratio r (upper r))^10 := by
        apply pow_le_pow_left₀ (q_pos _).le
        simpa only [q_eq] using ih
      calc
        _ = 10*q (r+1) := by rw [q_eq,pow_succ]; ring
        _ ≤ ((9:ℕ).factorial:ℚ)*q (r+1) :=
          mul_le_mul_of_nonneg_right (by norm_num [Nat.factorial]) (q_pos _).le
        _ = ((9:ℕ).factorial:ℚ)*q (r+1)^10 / q (r+1)^9 := by
          rw [show (10:ℕ)=9+1 by decide,pow_succ]
          field_simp
        _ ≤ _ := (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hh (by positivity)) (pow_pos (q_pos _) _).le).trans
            (ratio_scale_up blockLower _ _)

end BlockBounds


theorem q_ge_ten (r : ℕ) : (10:ℚ) ≤ q r := by
  unfold q
  exact_mod_cast p_ge_ten r

theorem ratio_at_one (r : ℕ) : ratio r 1 < 1 := by
  have hq := q_ge_ten r
  simpa [ratio] using (div_lt_one₀ (q_pos r)).2 (show (1:ℚ) < q r by linarith)

theorem ratio_at_two (r : ℕ) : ratio r 2 < (1/10:ℚ) := by
  have h : (10:ℚ)^2 ≤ q r ^ 2 := pow_le_pow_left₀ (by norm_num) (q_ge_ten r) 2
  norm_num at h
  change (2:ℚ)/q r ^ 2 < 1/10
  apply (div_lt_iff₀ (pow_pos (q_pos _) _)).2
  linarith

theorem lower_ge_two (r : ℕ) : 2 ≤ lower r := by
  have hh := scale_pos r
  unfold lower
  omega

theorem p_le_lower_sub_two (r : ℕ) : p r + 2 ≤ lower r := by
  have hh := scale_pos r
  rw [p_eq, lower]
  omega

theorem ratio_early (r n : ℕ) (hn : 2 ≤ n) (hnl : n < lower r) :
    ratio r n < (1/10:ℚ) := by
  by_cases hp : n ≤ p r
  · exact (noninc hn hp).trans_lt (ratio_at_two _)
  · cases r with
    | zero =>
      have hn21 : n ≤ 21 := by have : lower 0 = 22 := rfl; omega
      have hh : ratio 0 21 < (1/10:ℚ) := by norm_num [ratio,q,p,Nat.factorial]
      exact (nondec (by omega : p 0 ≤ n) hn21).trans_lt hh
    | succ r =>
      exact (nondec (by omega : p (r+1) ≤ n) hnl.le).trans_lt
        (lower_cert_succ Blocks.blockUpper r)

theorem ratio_late (r n : ℕ) (hn : upper r ≤ n) : 1 ≤ ratio r n := by
  calc
    _ ≤ (10:ℚ)^(r+2) := one_le_pow₀ (by norm_num)
    _ ≤ ratio r (upper r) := upper_cert Blocks.blockLower r
    _ ≤ ratio r n := nondec ((p_le_lower r).trans (upper_ge_lower r)) hn

theorem term_bounds (r n : ℕ) (hn : 2 ≤ n) (ht : hasQuotient (r+1) n) :
    lower r ≤ n ∧ n < upper r := by
  have h := (isTerm_iff r n (by omega)).mp ht
  constructor
  · by_contra! hh
    exact (ratio_early r n hn hh).not_ge h.1
  · by_contra! hh
    exact h.2.not_ge (ratio_late r n hh)

theorem upper_before_lower {r s : ℕ} (hrs : r < s) : upper r + 1 < lower s := by
  have h := scale_pos r
  have h' : upper r+1 < lower (r+1) := by rw [lower_succ,lower,upper]; omega
  apply h'.trans_le
  unfold lower
  exact Nat.mul_le_mul_left 22 (Nat.pow_le_pow_right (by decide : 0 < 10) hrs)

theorem equal_quotient {r s n : ℕ} (hn : 2 ≤ n)
    (h : hasQuotient (r+1) n) (h' : hasQuotient (s+1) (n+1)) : r = s := by
  have hb := term_bounds r n hn h
  have hb' := term_bounds s (n+1) (by omega) h'
  rcases lt_trichotomy r s with hr | hr | hr
  · have := upper_before_lower hr
    omega
  · exact hr
  · have := upper_before_lower hr
    omega

theorem pair (r : ℕ) :
    ∃ n : ℕ, hasQuotient (r+1) n ∧ hasQuotient (r+1) (n+1) := by
  have ex : ∃ z : ℕ, 2 ≤ z ∧ 1 ≤ ratio r z :=
    ⟨upper r, (lower_ge_two r).trans (upper_ge_lower r), ratio_late r _ le_rfl⟩
  let z := Nat.find ex
  have zspec : 2 ≤ z ∧ 1 ≤ ratio r z := Nat.find_spec ex
  have zu : z ≤ upper r := Nat.find_min' ex ⟨(lower_ge_two r).trans (upper_ge_lower r),
    ratio_late r _ le_rfl⟩
  have zl : lower r ≤ z := by
    by_contra! h
    exact (ratio_early r z zspec.1 h).not_ge (by linarith [zspec.2])
  let n := z-2
  have hn : p r ≤ n := by
    have := p_le_lower_sub_two r
    dsimp [n]
    omega
  have hn0 : 2 ≤ n := (by have := p_ge_ten r; omega)
  have hz : n+2=z := by dsimp [n]; omega
  have hbefore (i : ℕ) (hi : 2 ≤ i) (hiz : i < z) : ratio r i < 1 := by
    by_contra! h
    exact Nat.find_min ex hiz ⟨hi,h⟩
  have hsmall (i : ℕ) (hi : i+1 ≤ upper r) : ratio r (i+1) ≤ (31/10:ℚ) * ratio r i := by
    rw [ratio_succ]
    apply mul_le_mul_of_nonneg_right _ (ratio_pos _ _).le
    apply (div_le_iff₀ (q_pos r)).2
    have hh : (i:ℚ)+1 ≤ (upper r:ℚ) := by exact_mod_cast hi
    exact hh.trans (upper_scaled r)
  have h₁ := hsmall n (by omega)
  have h₂ := hsmall (n+1) (by omega)
  rw [hz] at h₂
  have e : (1/10:ℚ) ≤ ratio r n := by linarith [zspec.2,h₁,h₂]
  have e' : (1/10:ℚ) ≤ ratio r (n+1) := e.trans (nondec hn (by omega))
  exact ⟨n, (isTerm_iff r n (by omega)).mpr ⟨e,hbefore n hn0 (by omega)⟩,
    (isTerm_iff r (n+1) (by omega)).mpr ⟨e',hbefore (n+1) (by omega) (by omega)⟩⟩

theorem triple : ∃ k n : ℕ, 0 < k ∧ ∀ i < 3, hasQuotient k (n+i) := by
  refine ⟨1,22,by decide,?_⟩
  intro i hi
  interval_cases i <;> (unfold hasQuotient digitCount; decide)

theorem any_quotient {n : ℕ} (hn : 0 < n) (hd : n ∣ digitCount n) :
    ∃ r : ℕ, hasQuotient (r+1) n := by
  obtain ⟨k,hk⟩ := hd
  have hpos : 0 < digitCount n :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) n.factorial).2
      (by simpa using Nat.succ_le_of_lt (Nat.factorial_pos n))
  have hk0 : 0 < k := by
    by_contra! h
    have : k=0 := by omega
    rw [this,mul_zero] at hk
    omega
  use k-1
  have hK : k-1+1=k := by omega
  use hn
  rw [hK,hk,mul_comm]

theorem no_four : ¬ ∃ n : ℕ, 0 < n ∧ ∀ i < 4, (n+i) ∣ digitCount (n+i) := by
  rintro ⟨n,hn,h⟩
  have hn2 : 2 ≤ n := by
    by_contra! hh
    have he : n=1 := by omega
    subst n
    have hf := h 1 (by decide)
    exact (by decide : ¬ 2 ∣ digitCount 2) hf
  have h0 : n ∣ digitCount n := by simpa using h 0 (by decide)
  obtain ⟨r,hr⟩ := any_quotient hn h0
  obtain ⟨s,hs⟩ := any_quotient (by omega) (h 1 (by decide))
  obtain ⟨t,ht⟩ := any_quotient (by omega) (h 2 (by decide))
  obtain ⟨u,hu⟩ := any_quotient (by omega) (h 3 (by decide))
  have hr₁ := equal_quotient hn2 hr hs
  have hr₂ := equal_quotient (n := n+1) (by omega) hs ht
  have hr₃ := equal_quotient (n := n+2) (by omega) ht hu
  subst s
  subst t
  subst u
  have hl := (term_bounds r n hn2 hr).1
  have hstep (i : ℕ) (hi : n ≤ i) : (22/10:ℚ) * ratio r i ≤ ratio r (i+1) := by
    rw [ratio_succ]
    apply mul_le_mul_of_nonneg_right _ (ratio_pos r i).le
    rw [le_div_iff₀ (q_pos r), lower_scaled]
    have hh : lower r ≤ i+1 := by omega
    exact_mod_cast hh
  have hstart := ((isTerm_iff r n hn).mp hr).1
  have hend := ((isTerm_iff r (n+3) (by omega)).mp hu).2
  have h₁ := hstep n le_rfl
  have h₂ := hstep (n+1) (by omega)
  have h₃ := hstep (n+2) (by omega)
  linarith

end DividingFactDigits

theorem OMA.solution : type_of% @OMA.S_oeis_a058814.main := by
  refine ⟨?_,DividingFactDigits.triple,DividingFactDigits.no_four⟩
  intro k hk
  have h := DividingFactDigits.pair (k-1)
  rwa [show k-1+1=k by omega] at h

