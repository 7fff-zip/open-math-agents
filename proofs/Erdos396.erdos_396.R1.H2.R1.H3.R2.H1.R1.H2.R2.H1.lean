import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2
import Mathlib

/-!
# Deficient cofactors below a prime power

For a prime p at least 19, at most 2 (p-1)^r numbers q below p^r have fewer carries in q + q
(base p, read as the p-adic valuation of the central binomial coefficient) than their own
p-adic valuation.

Write q = q' p + d with a last digit d. The carries of q are at least those of q', plus one when
2 d reaches p. So the weighted sums T(r) of (1/2)^carries and V(r) of 2^valuation (1/2)^carries
over q below p^r satisfy T(r+1) at most a T(r) and V(r+1) at most 2 V(r) + (a-1) T(r), where a,
the sum over digits of (1/2 when 2 d reaches p, else 1), lies between 3 and p - 1.
Hence V(r) is at most 2 a^r, and every counted q has weight at least 2, so the count is at most
a^r, which is at most (p-1)^r.
-/

namespace Erdos396CarryCount

-- The next three lemmas are copied verbatim from betaww's parent reduction file
-- reductions/Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R1.H2.R2.lean (PR 74182).
theorem centralBinom_factorization_short_shift {m i p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hm : p ∣ m) (hi : i < p) :
    (m + i).centralBinom.factorization p = m.centralBinom.factorization p +
      (if p ≤ 2 * i then (2 * m + p).factorization p else 0) := by
  induction i with
  | zero => simp [ne_of_gt hi]
  | succ i ih =>
    have hodd := hp.eq_two_or_odd.resolve_left (by omega)
    have htwo : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    have hden : ¬ p ∣ m + i + 1 := by
      rw [Nat.add_assoc, Nat.dvd_add_right hm]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hrec := congrArg (fun n : ℕ => n.factorization p)
      (Nat.succ_mul_centralBinom_succ (m + i))
    simp only [Nat.factorization_mul (by omega : m + i + 1 ≠ 0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by omega : 2 * (2 * (m + i) + 1) ≠ 0) (Nat.centralBinom_ne_zero _),
      Nat.factorization_mul (by decide : 2 ≠ 0) (by omega : 2 * (m + i) + 1 ≠ 0),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd htwo,
      Nat.factorization_eq_zero_of_not_dvd hden, zero_add] at hrec
    rw [show m + (i + 1) = m + i + 1 by omega, hrec, ih (by omega)]
    by_cases he : 2 * i + 1 = p
    · rw [show 2 * (m + i) + 1 = 2 * m + p by omega, if_neg (by omega), if_pos (by omega)]
      omega
    · have hn : ¬ p ∣ 2 * (m + i) + 1 := by
        rw [show 2 * (m + i) + 1 = 2 * m + (2 * i + 1) by omega,
          Nat.dvd_add_right (dvd_mul_of_dvd_right hm 2)]
        intro hd
        exact he (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega))
      rw [Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
      by_cases hb : p ≤ 2 * i
      · rw [if_pos hb, if_pos (by omega)]
      · rw [if_neg hb, if_neg (by omega)]

lemma central_factorial_balance (n p : ℕ) :
    n.centralBinom.factorization p + n.factorial.factorization p + n.factorial.factorization p =
      (2 * n).factorial.factorization p := by
  have h : n.centralBinom * n.factorial * n.factorial = (2 * n).factorial := by
    simpa [Nat.centralBinom_eq_two_mul_choose, two_mul] using
      (Nat.choose_mul_factorial_mul_factorial (n := n + n) (k := n) (by omega))
  have hv := congrArg (fun x : ℕ => x.factorization p) h
  simpa [Nat.factorization_mul, Nat.centralBinom_ne_zero, Nat.factorial_ne_zero,
    Finsupp.add_apply] using hv

lemma scale_central {p : ℕ} (hp : p.Prime) (q : ℕ) :
    (p*q).centralBinom.factorization p = q.centralBinom.factorization p := by
  have h := central_factorial_balance (p*q) p
  rw [show 2 * (p * q) = p * (2*q) by ring, Nat.factorization_factorial_mul hp,
    Nat.factorization_factorial_mul hp] at h
  have hq := central_factorial_balance q p
  omega

lemma sum_range_mul_split (f : ℕ → ℚ) (m n : ℕ) :
    ∑ x ∈ Finset.range (m * n), f x =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, f (i * n + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- Carry count of q + q in base p, read as the p-adic valuation of the central binomial. -/
def car (p q : ℕ) : ℕ := q.centralBinom.factorization p

/-- Digit weight: one half for a digit whose double reaches p, else one. -/
def wt (p d : ℕ) : ℚ := if p ≤ 2 * d then 1 / 2 else 1

/-- Weight of a nonzero q: two to the valuation, halved once per carry. -/
def gw (p q : ℕ) : ℚ := if q = 0 then 0 else (2 : ℚ) ^ (q.factorization p) * (1 / 2) ^ (car p q)

lemma car_shift {p q d : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hd : d < p) :
    car p q + (if p ≤ 2 * d then 1 else 0) ≤ car p (q * p + d) := by
  unfold car
  rw [centralBinom_factorization_short_shift hp hp2 (dvd_mul_left p q) hd,
    show q * p = p * q from mul_comm q p, scale_central hp q]
  split_ifs with hb
  · have hne : 2 * (p * q) + p ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le hp.pos (Nat.le_add_left p _))
    have h1 : 1 ≤ (2 * (p * q) + p).factorization p :=
      (hp.dvd_iff_one_le_factorization hne).mp ⟨2 * q + 1, by ring⟩
    omega
  · omega

lemma pt_T {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (i j : ℕ) (hj : j < p) :
    (1 / 2 : ℚ) ^ (car p (i * p + j)) ≤ (1 / 2) ^ (car p i) * wt p j := by
  have h := car_shift (q := i) hp hp2 hj
  calc (1 / 2 : ℚ) ^ (car p (i * p + j))
      ≤ (1 / 2) ^ (car p i + (if p ≤ 2 * j then 1 else 0)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h
    _ = (1 / 2) ^ (car p i) * wt p j := by
        rw [pow_add]; unfold wt; split_ifs <;> simp

lemma pt_V {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (i j : ℕ) (hj : j < p) (hj0 : j ≠ 0) :
    gw p (i * p + j) ≤ (1 / 2) ^ (car p i) * wt p j := by
  have hnd : ¬ p ∣ i * p + j := by
    rw [Nat.dvd_add_right (dvd_mul_left p i)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) hj
  unfold gw
  rw [if_neg (by omega), Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero, one_mul]
  exact pt_T hp hp2 i j hj

lemma pt_V0 {p : ℕ} (hp : p.Prime) (i : ℕ) : gw p (i * p + 0) = 2 * gw p i := by
  unfold gw
  rw [add_zero]
  by_cases hi : i = 0
  · simp [hi]
  · rw [if_neg (mul_ne_zero hi hp.ne_zero), if_neg hi]
    have hc : car p (i * p) = car p i := by
      unfold car; rw [mul_comm]; exact scale_central hp i
    rw [hc, Nat.factorization_mul hi hp.ne_zero, Finsupp.add_apply, hp.factorization_self,
      pow_succ]
    ring

lemma T_step {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (r : ℕ) :
    ∑ q ∈ Finset.range (p ^ (r + 1)), (1 / 2 : ℚ) ^ (car p q) ≤
      (∑ d ∈ Finset.range p, wt p d) * ∑ q ∈ Finset.range (p ^ r), (1 / 2 : ℚ) ^ (car p q) := by
  rw [pow_succ, sum_range_mul_split, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_comm (wt p j)]
  exact pt_T hp hp2 i j (Finset.mem_range.mp hj)

lemma wt_zero (p : ℕ) (hp : 0 < p) : wt p 0 = 1 := by
  unfold wt; rw [if_neg (by omega)]

lemma V_step {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (r : ℕ) :
    ∑ q ∈ Finset.range (p ^ (r + 1)), gw p q ≤
      2 * ∑ q ∈ Finset.range (p ^ r), gw p q +
        (∑ d ∈ Finset.range p, wt p d - 1) *
          ∑ q ∈ Finset.range (p ^ r), (1 / 2 : ℚ) ^ (car p q) := by
  rw [pow_succ, sum_range_mul_split, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hr : Finset.range p = Finset.range ((p - 1) + 1) := by congr 1; omega
  rw [hr, Finset.sum_range_succ', Finset.sum_range_succ' (fun d => wt p d),
    wt_zero p hp.pos, pt_V0 hp i]
  have hs : ∑ j ∈ Finset.range (p - 1), gw p (i * p + (j + 1)) ≤
      ∑ j ∈ Finset.range (p - 1), (1 / 2 : ℚ) ^ (car p i) * wt p (j + 1) := by
    apply Finset.sum_le_sum
    intro j hj
    have := Finset.mem_range.mp hj
    exact pt_V hp hp2 i (j + 1) (by omega) (by omega)
  rw [← Finset.mul_sum] at hs
  linarith

lemma count_le {p : ℕ} (r : ℕ) :
    ((((Finset.range (p ^ r)).filter (fun q : ℕ =>
      q.centralBinom.factorization p < q.factorization p)).card : ℕ) : ℚ) ≤
      (∑ q ∈ Finset.range (p ^ r), gw p q) / 2 := by
  have hnn : ∀ q, 0 ≤ gw p q := by
    intro q; unfold gw; split_ifs <;> positivity
  have h1 : ∀ q ∈ (Finset.range (p ^ r)).filter (fun q : ℕ =>
      q.centralBinom.factorization p < q.factorization p), (1 : ℚ) ≤ gw p q / 2 := by
    intro q hq
    have hlt := (Finset.mem_filter.mp hq).2
    have hq0 : q ≠ 0 := by
      rintro rfl
      simp at hlt
    obtain ⟨k, hk⟩ : ∃ k, q.factorization p = car p q + 1 + k :=
      ⟨q.factorization p - (car p q + 1), by unfold car; omega⟩
    unfold gw
    rw [if_neg hq0, hk, pow_add, pow_add]
    have e : (2 : ℚ) ^ (car p q) * (1 / 2) ^ (car p q) = 1 := by
      rw [← mul_pow]; norm_num
    rw [show (2 : ℚ) ^ (car p q) * 2 ^ 1 * 2 ^ k * (1 / 2) ^ (car p q) / 2 =
      ((2 : ℚ) ^ (car p q) * (1 / 2) ^ (car p q)) * 2 ^ k by ring, e, one_mul]
    exact one_le_pow₀ (by norm_num)
  have hc := Finset.card_nsmul_le_sum _ _ _ h1
  rw [nsmul_eq_mul, mul_one] at hc
  refine hc.trans ?_
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun q _ _ => hnn q)

lemma a_ge {p : ℕ} (hp19 : 19 ≤ p) : (3 : ℚ) ≤ ∑ d ∈ Finset.range p, wt p d := by
  have h := Finset.card_nsmul_le_sum (Finset.range p) (wt p) (1 / 2 : ℚ)
    (fun d _ => by unfold wt; split_ifs <;> norm_num)
  rw [Finset.card_range, nsmul_eq_mul] at h
  have : (19 : ℚ) ≤ p := by exact_mod_cast hp19
  linarith

lemma a_le {p : ℕ} (hp19 : 19 ≤ p) : ∑ d ∈ Finset.range p, wt p d ≤ (p : ℚ) - 1 := by
  have hr : Finset.range p = Finset.range ((p - 2) + 1 + 1) := by congr 1; omega
  rw [hr, Finset.sum_range_succ, Finset.sum_range_succ]
  have w1 : wt p (p - 2) = 1 / 2 := by unfold wt; rw [if_pos (by omega)]
  have w2 : wt p (p - 2 + 1) = 1 / 2 := by unfold wt; rw [if_pos (by omega)]
  rw [w1, w2]
  have h := Finset.sum_le_card_nsmul (Finset.range (p - 2)) (wt p) (1 : ℚ)
    (fun d _ => by unfold wt; split_ifs <;> norm_num)
  rw [Finset.card_range, nsmul_eq_mul, mul_one] at h
  have hc : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hc] at h
  linarith

theorem count_bound : ∀ p : ℕ, p.Prime → 19 ≤ p → ∀ r : ℕ,
    ((Finset.range (p ^ r)).filter (fun q : ℕ =>
      q.centralBinom.factorization p < q.factorization p)).card ≤ 2 * (p - 1) ^ r := by
  intro p hp hp19 r
  have hp2 : 2 < p := by omega
  have ha3 := a_ge hp19
  have hale := a_le hp19
  set a := ∑ d ∈ Finset.range p, wt p d with ha
  have key : ∀ r : ℕ, (∑ q ∈ Finset.range (p ^ r), (1 / 2 : ℚ) ^ (car p q)) ≤ a ^ r ∧
      (∑ q ∈ Finset.range (p ^ r), gw p q) ≤ 2 * a ^ r := by
    intro r
    induction r with
    | zero =>
      constructor
      · simp [car]
      · simp [gw]
    | succ r ih =>
      obtain ⟨hT, hV⟩ := ih
      have hT0 : 0 ≤ ∑ q ∈ Finset.range (p ^ r), (1 / 2 : ℚ) ^ (car p q) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hpow : 0 < a ^ r := pow_pos (by linarith) r
      constructor
      · calc _ ≤ a * ∑ q ∈ Finset.range (p ^ r), (1 / 2 : ℚ) ^ (car p q) := T_step hp hp2 r
          _ ≤ a * a ^ r := mul_le_mul_of_nonneg_left hT (by linarith)
          _ = a ^ (r + 1) := by ring
      · calc _ ≤ 2 * ∑ q ∈ Finset.range (p ^ r), gw p q +
              (a - 1) * ∑ q ∈ Finset.range (p ^ r), (1 / 2 : ℚ) ^ (car p q) := V_step hp hp2 r
          _ ≤ 2 * (2 * a ^ r) + (a - 1) * a ^ r := by
            gcongr
            linarith
          _ ≤ 2 * a ^ (r + 1) := by
            rw [pow_succ]
            nlinarith
  have hc := count_le (p := p) r
  have hV := (key r).2
  have hpm : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hfin : (((Finset.range (p ^ r)).filter (fun q : ℕ =>
      q.centralBinom.factorization p < q.factorization p)).card : ℚ) ≤
      2 * ((p - 1 : ℕ) : ℚ) ^ r := by
    rw [hpm]
    have h1 : a ^ r ≤ ((p : ℚ) - 1) ^ r := pow_le_pow_left₀ (by linarith) hale r
    have h2 : 0 ≤ ((p : ℚ) - 1) ^ r := pow_nonneg (by linarith) r
    linarith
  exact_mod_cast hfin

end Erdos396CarryCount

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2.H1 :=
  Erdos396CarryCount.count_bound
