import OMAReductions.R_oeis_a360659_R1
import Mathlib

/-
Proof of oeis-a360659.R1.H2: a(n) < L(n) for n > 20, where L(n) = S (fun _ => -1) n is the
summatory Liouville function.

Idea: flip the sign of one prime p with n < p * p from -1 to +1. Only the multiples p * j with
j <= n / p < p change, each from -lambda(j) to +lambda(j), so the new sum is L(n) + 2 L(n / p).
It suffices that L(n / p) < 0. Cases:
* n >= 9216: Bertrand gives a prime p in (n / 96, 2 (n / 96)], so 48 <= n / p <= 95, and
  L(m) < 0 for all 48 <= m <= 95 (kernel-checked table of lambda up to 95).
* 77 <= n < 9216: a chain of 16 primes q (11, 13, ..., 1301) with n in [7q, 10q), so n / q is
  7, 8 or 9, where L is negative.
* 21 <= n <= 76: primes 7, 11, 13, 17, 19, 23 with n / q = 3 (L(3) = -1), except
  28 <= n <= 32, where flipping the prime 2 is checked directly from a table.
The bound a(n) <= S s n uses that every sum is at least -n, so the set has a lower bound.
-/

namespace OMA.P_a360659
open OMA.S_oeis_a360659

theorem val_eq_prod (s : ℕ → ℤ) (k : ℕ) :
    val s k = k.factorization.prod (fun p e => s p ^ e) := by
  rw [Nat.prod_factorization_eq_prod_primeFactors]; rfl

theorem val_mul (s : ℕ → ℤ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    val s (a * b) = val s a * val s b := by
  rw [val_eq_prod, val_eq_prod, val_eq_prod, Nat.factorization_mul ha hb,
    Finsupp.prod_add_index']
  · intro; simp
  · intros; exact pow_add _ _ _

theorem val_prime (s : ℕ → ℤ) {p : ℕ} (hp : p.Prime) : val s p = s p := by
  rw [val_eq_prod, hp.factorization, Finsupp.prod_single_index] <;> simp

theorem val_one (s : ℕ → ℤ) : val s 1 = 1 := by simp [val]

theorem val_congr {s s' : ℕ → ℤ} {k : ℕ} (h : ∀ q ∈ k.primeFactors, s q = s' q) :
    val s k = val s' k := by
  unfold val
  exact Finset.prod_congr rfl (fun q hq => by rw [h q hq])

theorem val_pm (s : ℕ → ℤ) (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) (k : ℕ) :
    val s k = 1 ∨ val s k = -1 := by
  unfold val
  apply Finset.prod_induction _ (fun x : ℤ => x = 1 ∨ x = -1)
  · rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  · simp
  · intro q hq
    rcases hs q (Nat.prime_of_mem_primeFactors hq) with h | h <;> rw [h]
    · simp
    · exact neg_one_pow_eq_or ℤ _

theorem S_zero (s : ℕ → ℤ) : S s 0 = 0 := by simp [S]

theorem S_succ (s : ℕ → ℤ) (n : ℕ) : S s (n + 1) = S s n + val s (n + 1) := by
  unfold S; rw [Finset.sum_Icc_succ_top (by omega)]

theorem S_ge (s : ℕ → ℤ) (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) (n : ℕ) :
    -(n : ℤ) ≤ S s n := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [S_succ]
    rcases val_pm s hs (n + 1) with h | h <;> rw [h] <;> push_cast <;> linarith

theorem a_le (s : ℕ → ℤ) (hs : ∀ p : ℕ, p.Prime → s p = 1 ∨ s p = -1) (n : ℕ) :
    a n ≤ S s n := by
  apply csInf_le
  · refine ⟨-(n : ℤ), ?_⟩
    rintro v ⟨s', hs', rfl⟩
    exact S_ge s' hs' n
  · exact ⟨s, hs, rfl⟩

/-- Signs `+1` at `p` and `-1` at every other prime. -/
def flip (p : ℕ) : ℕ → ℤ := fun q => if q = p then 1 else -1

theorem flip_pm (p : ℕ) : ∀ q : ℕ, q.Prime → flip p q = 1 ∨ flip p q = -1 := by
  intro q _; unfold flip; split_ifs <;> simp

theorem neg_pm : ∀ q : ℕ, q.Prime → (fun _ => (-1 : ℤ)) q = 1 ∨ (fun _ => (-1 : ℤ)) q = -1 := by
  intro q _; simp

theorem val_flip_of_not_dvd {p k : ℕ} (h : ¬ p ∣ k) :
    val (flip p) k = val (fun _ => -1) k := by
  apply val_congr
  intro q hq
  have hqp : q ≠ p := by
    rintro rfl; exact h (Nat.dvd_of_mem_primeFactors hq)
  simp [flip, hqp]

/-- Flipping one prime `p` with `n < p * p` changes the sum by `2 L(n / p)`. -/
theorem S_flip (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n < p * p) :
    S (flip p) n = S (fun _ => -1) n + 2 * S (fun _ => -1) (n / p) := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    have ih := ih (by omega)
    rw [S_succ, S_succ, ih]
    by_cases hd : p ∣ n + 1
    · obtain ⟨j, hj⟩ := hd
      have hp0 := hp.pos
      have hj0 : j ≠ 0 := by rintro rfl; simp at hj
      have hjp : j < p := by
        by_contra hc
        push Not at hc
        have : p * p ≤ p * j := Nat.mul_le_mul_left p hc
        omega
      have hndj : ¬ p ∣ j := fun h => absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) h) (by omega)
      have e1 : (n + 1) / p = j := by rw [hj]; exact Nat.mul_div_cancel_left j hp0
      have e2 : n / p = j - 1 := by
        have : n = p * (j - 1) + (p - 1) := by
          obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          simp only [Nat.add_sub_cancel]
          rw [Nat.mul_add] at hj; omega
        rw [this, Nat.mul_add_div hp0, Nat.div_eq_of_lt (by omega)]; simp
      rw [Nat.succ_div_of_dvd ⟨j, hj⟩, e2]
      have ej : j - 1 + 1 = j := by omega
      rw [hj, val_mul _ hp.ne_zero hj0, val_mul _ hp.ne_zero hj0, val_prime _ hp, val_prime _ hp,
        val_flip_of_not_dvd hndj]
      have hS := S_succ (fun _ => (-1 : ℤ)) (j - 1)
      rw [ej] at hS
      rw [ej, hS]
      simp [flip]
      ring
    · rw [Nat.succ_div_of_not_dvd hd, val_flip_of_not_dvd hd]
      ring

theorem lt_of_flip (p : ℕ) (hp : p.Prime) (n : ℕ) (hn : n < p * p)
    (hL : S (fun _ => -1) (n / p) < 0) : a n < S (fun _ => -1) n := by
  have h1 := a_le (flip p) (flip_pm p) n
  rw [S_flip p hp n hn] at h1
  linarith

theorem lt_of_witness (q m n : ℕ) (hq : q.Prime) (hL : S (fun _ => -1) m < 0)
    (h1 : m * q ≤ n) (h2 : n < (m + 1) * q) (h3 : n < q * q) :
    a n < S (fun _ => -1) n := by
  have hq0 := hq.pos
  have hm : n / q = m := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hq0).mpr h2)
    · exact (Nat.le_div_iff_mul_le hq0).mpr h1
  exact lt_of_flip q hq n h3 (hm ▸ hL)

/-- Generic table lemma: a table obeying the multiplicative recursion gives `val`. -/
theorem table (s : ℕ → ℤ) (t : ℕ → ℤ) (P : List ℕ) (hP : ∀ q ∈ P, q.Prime) (N : ℕ)
    (h1 : t 1 = 1)
    (hc : ∀ k ∈ List.range (N + 1), 2 ≤ k → ∃ q ∈ P, k % q = 0 ∧ t k = s q * t (k / q)) :
    ∀ k, 1 ≤ k → k ≤ N → val s k = t k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hkN
    rcases Nat.lt_or_ge k 2 with hk | hk
    · obtain rfl : k = 1 := by omega
      rw [val_one, h1]
    · obtain ⟨q, hqP, hqd, hqt⟩ := hc k (List.mem_range.mpr (by omega)) hk
      have hq := hP q hqP
      have hdvd : q ∣ k := Nat.dvd_of_mod_eq_zero hqd
      have hkq : q * (k / q) = k := Nat.mul_div_cancel' hdvd
      have hle : q ≤ k := Nat.le_of_dvd (by omega) hdvd
      have hpos : 1 ≤ k / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by omega)
      have hlt : k / q < k := Nat.div_lt_self (by omega) hq.one_lt
      rw [hqt, ← ih (k / q) hlt hpos (by omega), ← val_prime s hq, ← val_mul s hq.ne_zero (by omega),
        hkq]

def P95 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89]

theorem P95_prime : ∀ q ∈ P95, q.Prime := by
  intro q hq
  simp only [P95, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

def lamL : List ℤ := [0, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, 1,
  1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, 1, -1, -1,
  1, -1, 1, -1, -1, 1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1,
  -1, 1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1]

def lam2L : List ℤ := [0, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, -1, -1, -1, -1, 1, 1, -1, 1, -1, -1,
  1, -1, -1, -1, 1, -1, -1, -1, -1, 1, -1, 1]

def lamT (k : ℕ) : ℤ := lamL.getD k 0
def lam2T (k : ℕ) : ℤ := lam2L.getD k 0

theorem lam_val : ∀ k, 1 ≤ k → k ≤ 95 → val (fun _ => -1) k = lamT k :=
  table _ lamT P95 P95_prime 95 rfl (by decide +kernel)

theorem lam2_val : ∀ k, 1 ≤ k → k ≤ 32 → val (flip 2) k = lam2T k :=
  table _ lam2T P95 P95_prime 32 rfl (by decide +kernel)

theorem S_table (s : ℕ → ℤ) (t : ℕ → ℤ) (N : ℕ) (h : ∀ k, 1 ≤ k → k ≤ N → val s k = t k)
    (m : ℕ) (hm : m ≤ N) : S s m = ∑ k ∈ Finset.Icc 1 m, t k := by
  unfold S
  exact Finset.sum_congr rfl (fun k hk => by
    rw [Finset.mem_Icc] at hk; exact h k hk.1 (by omega))

theorem L_neg_big : ∀ m ∈ List.range' 48 48, (∑ k ∈ Finset.Icc 1 m, lamT k) < 0 := by
  decide +kernel


theorem L_table (m : ℕ) (hm : m ≤ 95) : S (fun _ => -1) m = ∑ k ∈ Finset.Icc 1 m, lamT k :=
  S_table _ _ 95 lam_val m hm

theorem L3 : S (fun _ => -1) 3 < 0 := by rw [L_table 3 (by norm_num)]; decide +kernel
theorem L7 : S (fun _ => -1) 7 < 0 := by rw [L_table 7 (by norm_num)]; decide +kernel
theorem L8 : S (fun _ => -1) 8 < 0 := by rw [L_table 8 (by norm_num)]; decide +kernel
theorem L9 : S (fun _ => -1) 9 < 0 := by rw [L_table 9 (by norm_num)]; decide +kernel

theorem L_big (m : ℕ) (h1 : 48 ≤ m) (h2 : m ≤ 95) : S (fun _ => -1) m < 0 := by
  rw [L_table m h2]
  exact L_neg_big m (List.mem_range'_1.mpr ⟨h1, by omega⟩)

theorem flip2_check : ∀ n ∈ List.range' 28 5,
    (∑ k ∈ Finset.Icc 1 n, lam2T k) < ∑ k ∈ Finset.Icc 1 n, lamT k := by
  decide +kernel

theorem case_flip2 (n : ℕ) (h1 : 28 ≤ n) (h2 : n ≤ 32) : a n < S (fun _ => -1) n := by
  have ha := a_le (flip 2) (flip_pm 2) n
  rw [S_table _ _ 32 lam2_val n h2] at ha
  rw [L_table n (by omega)]
  exact lt_of_le_of_lt ha (flip2_check n (List.mem_range'_1.mpr ⟨h1, by omega⟩))

theorem chain_w (q n : ℕ) (hq : q.Prime) (hq11 : 11 ≤ q) (h1 : 7 * q ≤ n) (h2 : n < 10 * q) :
    a n < S (fun _ => -1) n := by
  have hqq : 10 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
  by_cases c8 : n < 8 * q
  · exact lt_of_witness q 7 n hq L7 (by omega) (by omega) (by omega)
  by_cases c9 : n < 9 * q
  · exact lt_of_witness q 8 n hq L8 (by omega) (by omega) (by omega)
  · exact lt_of_witness q 9 n hq L9 (by omega) (by omega) (by omega)

theorem case_mid (n : ℕ) (h1 : 77 ≤ n) (h2 : n < 9216) : a n < S (fun _ => -1) n := by
  by_cases c11 : n < 110
  · exact chain_w 11 n (by norm_num) (by norm_num) (by omega) c11
  by_cases c13 : n < 130
  · exact chain_w 13 n (by norm_num) (by norm_num) (by omega) c13
  by_cases c17 : n < 170
  · exact chain_w 17 n (by norm_num) (by norm_num) (by omega) c17
  by_cases c23 : n < 230
  · exact chain_w 23 n (by norm_num) (by norm_num) (by omega) c23
  by_cases c31 : n < 310
  · exact chain_w 31 n (by norm_num) (by norm_num) (by omega) c31
  by_cases c43 : n < 430
  · exact chain_w 43 n (by norm_num) (by norm_num) (by omega) c43
  by_cases c61 : n < 610
  · exact chain_w 61 n (by norm_num) (by norm_num) (by omega) c61
  by_cases c83 : n < 830
  · exact chain_w 83 n (by norm_num) (by norm_num) (by omega) c83
  by_cases c113 : n < 1130
  · exact chain_w 113 n (by norm_num) (by norm_num) (by omega) c113
  by_cases c157 : n < 1570
  · exact chain_w 157 n (by norm_num) (by norm_num) (by omega) c157
  by_cases c223 : n < 2230
  · exact chain_w 223 n (by norm_num) (by norm_num) (by omega) c223
  by_cases c317 : n < 3170
  · exact chain_w 317 n (by norm_num) (by norm_num) (by omega) c317
  by_cases c449 : n < 4490
  · exact chain_w 449 n (by norm_num) (by norm_num) (by omega) c449
  by_cases c641 : n < 6410
  · exact chain_w 641 n (by norm_num) (by norm_num) (by omega) c641
  by_cases c911 : n < 9110
  · exact chain_w 911 n (by norm_num) (by norm_num) (by omega) c911
  exact chain_w 1301 n (by norm_num) (by norm_num) (by omega) (by omega)

theorem case_big (n : ℕ) (hn : 9216 ≤ n) : a n < S (fun _ => -1) n := by
  obtain ⟨p, hp, hxp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 96) (by omega)
  have hp97 : 97 ≤ p := by omega
  have hpp : 96 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  have hlt : n < 96 * p := by omega
  have hle : 48 * p ≤ n := by omega
  apply lt_of_flip p hp n (by omega)
  apply L_big
  · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)
  · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp.pos).mpr (by linarith))

theorem main (n : ℕ) (hn : 20 < n) : a n < S (fun _ => -1) n := by
  by_cases hbig : 9216 ≤ n
  · exact case_big n hbig
  by_cases c1 : n ≤ 27
  · exact lt_of_witness 7 3 n (by norm_num) L3 (by omega) (by omega) (by omega)
  by_cases c2 : n ≤ 32
  · exact case_flip2 n (by omega) c2
  by_cases c3 : n ≤ 43
  · exact lt_of_witness 11 3 n (by norm_num) L3 (by omega) (by omega) (by omega)
  by_cases c4 : n ≤ 51
  · exact lt_of_witness 13 3 n (by norm_num) L3 (by omega) (by omega) (by omega)
  by_cases c5 : n ≤ 67
  · exact lt_of_witness 17 3 n (by norm_num) L3 (by omega) (by omega) (by omega)
  by_cases c6 : n ≤ 75
  · exact lt_of_witness 19 3 n (by norm_num) L3 (by omega) (by omega) (by omega)
  by_cases c7 : n ≤ 76
  · exact lt_of_witness 23 3 n (by norm_num) L3 (by omega) (by omega) (by omega)
  exact case_mid n (by omega) (by omega)

end OMA.P_a360659

theorem OMA.solution : OMA.R_oeis_a360659_R1.H2 := by
  intro n hn
  exact OMA.P_a360659.main n hn
