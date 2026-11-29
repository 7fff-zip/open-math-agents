import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1
import Mathlib.Data.Nat.Choose.Factorization

/-!
# A finite search criterion for aligned windows in Erdős problem 396

Write a window term as p*q and its endpoint as p*q+i, with i<p.
Below half the prime, q needs one more carry than its p-adic valuation.
Above half the prime, it needs only as many carries as its valuation.
Only primes up to twice the window length occur in the second case.

H1 bounds the number of deficient cofactors at a single prime. H2 counts
aligned candidates that pass the lower-half tests at one finite search bound.
The union bound then leaves one candidate that passes the upper-half tests too.
-/

-- Credit: @betaww
-- uses note #252720
-- The short-shift identity extends the lower-half invariance in that note.

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2

open scoped BigOperators

/-- A bound on the number of deficient cofactors below a prime power. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 19 ≤ p → ∀ r : ℕ,
    ((Finset.range (p ^ r)).filter (fun q : ℕ =>
      q.centralBinom.factorization p < q.factorization p)).card ≤ 2 * (p - 1) ^ r

/-- A family of aligned candidates at one finite search bound. Only offsets
in the lower half of a prime period need a carry test. -/
def H2 : Prop :=
  ∀ k : ℕ, 17 ≤ k →
    (∃ n : ℕ, n.descFactorial (k + 1) ∣ n.centralBinom) →
    ∃ X : ℕ, ∃ S : Finset ℕ,
      (k + 2) * (∑ p ∈ (Finset.Ioc (k + 2) (2 * (k + 2))).filter Nat.Prime,
        2 * (p - 1) ^ (Nat.log p X + 1)) < S.card ∧
      ∀ n ∈ S, n < X ∧ k + 2 ≤ n ∧
        ((k + 2).factorial *
          ∏ p ∈ (Finset.Ioc ((k + 2) / 2) (k + 2)).filter Nat.Prime, p) ∣ n + 1 ∧
        ∀ i < k + 2, ∀ p : ℕ, p.Prime → k + 2 < p → 2 * i < p → p ∣ n - i →
          ((n - i) / p).factorization p < ((n - i) / p).centralBinom.factorization p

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

lemma quotient_window_test {p q i : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 0 < q) (hi : i < p) :
    ((p*q).factorization p ≤ (p*q+i).centralBinom.factorization p) ↔
      (q.factorization p + (if 2*i < p then 1 else 0) ≤ q.centralBinom.factorization p) := by
  rw [centralBinom_factorization_short_shift hp hp2 (dvd_mul_right p q) hi,
    scale_central hp, Nat.factorization_mul hp.ne_zero hq.ne', Finsupp.add_apply,
    hp.factorization_self]
  by_cases hlo : 2*i < p
  · rw [if_pos hlo, if_neg (by omega)]
    omega
  · rw [if_neg hlo, if_pos (by omega)]
    rw [show 2 * (p*q) + p = p * (2*q+1) by ring,
      Nat.factorization_mul hp.ne_zero (by omega : 2*q+1 ≠ 0), Finsupp.add_apply,
      hp.factorization_self]
    by_cases hd : p ∣ q
    · have hn : ¬ p ∣ 2*q+1 := by
        rw [Nat.dvd_add_right (dvd_mul_of_dvd_right hd 2)]
        exact hp.not_dvd_one
      rw [Nat.factorization_eq_zero_of_not_dvd hn]
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      omega

theorem select_upper (h : H1) (L X : ℕ) (hL : 19 ≤ L) (S : Finset ℕ)
    (hS : ∀ n ∈ S, n < X ∧ L ≤ n)
    (hcount : L * (∑ p ∈ (Finset.Ioc L (2 * L)).filter Nat.Prime,
      2 * (p - 1) ^ (Nat.log p X + 1)) < S.card) :
    ∃ n ∈ S, ∀ i < L, ∀ p : ℕ, p.Prime → L < p → p ≤ 2 * i → p ∣ n - i →
      ((n - i) / p).factorization p ≤ ((n - i) / p).centralBinom.factorization p := by
  classical
  let primes := (Finset.Ioc L (2 * L)).filter Nat.Prime
  let bad (p : ℕ) := (Finset.range (p ^ (Nat.log p X + 1))).filter (fun q : ℕ =>
    q.centralBinom.factorization p < q.factorization p)
  let failures (i p : ℕ) := (bad p).image (fun q => p * q + i)
  let byOffset (i : ℕ) := primes.biUnion (failures i)
  let B := (Finset.range L).biUnion byOffset
  have hOffset (i : ℕ) :
      (byOffset i).card ≤ ∑ p ∈ primes, 2 * (p - 1) ^ (Nat.log p X + 1) := calc
    (byOffset i).card ≤ ∑ p ∈ primes, (failures i p).card := Finset.card_biUnion_le
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hpS
      obtain ⟨hpI, hp⟩ := Finset.mem_filter.mp hpS
      have hLp := (Finset.mem_Ioc.mp hpI).1
      exact (Finset.card_image_le (s := bad p)).trans (h p hp (by omega) _)
  have hB : B.card ≤ L * (∑ p ∈ primes, 2 * (p - 1) ^ (Nat.log p X + 1)) := calc
    B.card ≤ ∑ i ∈ Finset.range L, (byOffset i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range L, ∑ p ∈ primes, 2 * (p - 1) ^ (Nat.log p X + 1) :=
      Finset.sum_le_sum (fun i _ => hOffset i)
    _ = _ := by simp
  obtain ⟨n, hn, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card (hB.trans_lt hcount)
  refine ⟨n, hn, ?_⟩
  intro i hi p hp hLp hip hdvd
  by_contra hbad
  apply hnot
  obtain ⟨hnX, hnL⟩ := hS n hn
  have hqX : (n - i) / p < X :=
    ((Nat.div_le_self _ _).trans (Nat.sub_le n i)).trans_lt hnX
  have hq : (n - i) / p < p ^ (Nat.log p X + 1) :=
    hqX.trans (Nat.lt_pow_succ_log_self hp.one_lt X)
  have hpS : p ∈ primes := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hLp, by omega⟩, hp⟩
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, Finset.mem_biUnion.mpr
    ⟨p, hpS, Finset.mem_image.mpr ⟨(n - i) / p, ?_, ?_⟩⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, Nat.lt_of_not_ge hbad⟩
  · rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel (by omega)]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1.H2 := by
  intro hcount hsearch k hk hw
  obtain ⟨X, S, hsize, hS⟩ := hsearch k hk hw
  obtain ⟨n, hnS, hupper⟩ := select_upper hcount (k + 2) X (by omega) S
    (fun n hn => ⟨(hS n hn).1, (hS n hn).2.1⟩) hsize
  obtain ⟨_, hn, halign, hlower⟩ := hS n hnS
  refine ⟨n, hn, halign, ?_⟩
  intro i hi p hp hlarge hd
  let q := (n - i) / p
  have hmul : p * q = n - i := Nat.mul_div_cancel' hd
  have hend : p * q + i = n := by omega
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n - i) hd) hp.pos
  have htest : q.factorization p + (if 2 * i < p then 1 else 0) ≤
      q.centralBinom.factorization p := by
    by_cases low : 2 * i < p
    · rw [if_pos low]
      exact hlower i hi p hp hlarge low hd
    · rw [if_neg low, Nat.add_zero]
      exact hupper i hi p hp hlarge (by omega) hd
  have hv := (quotient_window_test hp (by omega) hq (by omega)).mpr htest
  rwa [hend, hmul] at hv

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R2_H1_R1_H2_R2
