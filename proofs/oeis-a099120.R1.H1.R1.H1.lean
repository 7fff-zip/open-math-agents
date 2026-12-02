import OMAReductions.R_oeis_a099120_R1_H1_R1
import Mathlib

namespace OMA.KempnerStructure

open OMA.S_oeis_a099120 OMA.R_oeis_a099120_R1

/-- A composite number other than four divides the factorial of its predecessor. -/
theorem composite_dvd_factorial_pred {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime) (h4 : n ≠ 4) :
    n ∣ (n - 1).factorial := by
  set a := n.minFac with ha
  have ha2 : 2 ≤ a := (Nat.minFac_prime (by omega)).two_le
  have hsq : a ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨b, hb⟩ : a ∣ n := Nat.minFac_dvd n
  have hab : a ≤ b := by
    by_contra hlt
    push Not at hlt
    have : n < a * a := by rw [hb]; exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
    nlinarith
  rcases Nat.lt_or_ge a b with hlt | hge
  · -- a < b: a * b divides b!, and b ≤ n - 1
    have h1 : a ∣ (b - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : a * b ∣ b.factorial := by
      have : b.factorial = b * (b - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
      rw [this, mul_comm a b]
      exact Nat.mul_dvd_mul_left b h1
    have hbn : b ≤ n - 1 := by
      have : 2 * b ≤ a * b := Nat.mul_le_mul_right b ha2
      omega
    have h3 := h2.trans (Nat.factorial_dvd_factorial hbn)
    rwa [← hb] at h3
  · have hab' : b = a := le_antisymm hge hab
    subst hab'
    have ha3 : 3 ≤ a := by
      by_contra h
      have : a = 2 := by omega
      apply h4
      rw [hb, this]
    have h1 : a ∣ (2 * a - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
    have h2 : a * (2 * a) ∣ (2 * a).factorial := by
      have : (2 * a).factorial = (2 * a) * (2 * a - 1).factorial :=
        (Nat.mul_factorial_pred (by omega)).symm
      rw [this, mul_comm a (2 * a)]
      exact Nat.mul_dvd_mul_left (2 * a) h1
    have hle : 2 * a ≤ n - 1 := by
      have : 3 * a ≤ a * a := Nat.mul_le_mul_right a ha3
      omega
    have h3 := (Nat.mul_dvd_mul_left a (Dvd.intro_left 2 rfl)).trans
      (h2.trans (Nat.factorial_dvd_factorial hle))
    rwa [← hb] at h3

/-- If n divides m! but not (m - 1)!, some prime factor of n divides m and occurs in n
to a higher power than in (m - 1)!. -/
theorem prime_gain {n m : ℕ} (hn : n ≠ 0) (hm : 1 ≤ m) (hdvd : n ∣ m.factorial)
    (hnot : ¬ n ∣ (m - 1).factorial) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ m ∧
      (m - 1).factorial.factorization p < n.factorization p := by
  have hf0 : (m - 1).factorial ≠ 0 := Nat.factorial_ne_zero _
  rw [← Nat.factorization_le_iff_dvd hn hf0] at hnot
  obtain ⟨p, hp⟩ : ∃ p, ¬ n.factorization p ≤ (m - 1).factorial.factorization p := by
    by_contra h
    push Not at h
    exact hnot (fun p => h p)
  push Not at hp
  have hpp : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime n hnp] at hp
    omega
  have hmf : m.factorial = m * (m - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
  have hle := (Nat.factorization_le_iff_dvd hn (Nat.factorial_ne_zero m)).2 hdvd p
  rw [hmf, Nat.factorization_mul (by omega) hf0] at hle
  simp only [Finsupp.add_apply] at hle
  refine ⟨p, hpp, Nat.dvd_of_factorization_pos (by omega),
    Nat.dvd_of_factorization_pos (by omega), hp⟩

end OMA.KempnerStructure

open OMA.S_oeis_a099120 OMA.R_oeis_a099120_R1 OMA.KempnerStructure in
theorem OMA.solution : OMA.R_oeis_a099120_R1_H1_R1.H1 := by
  intro k hk he hkp hk1p heq
  have hk2 : 2 ≤ k := by
    obtain ⟨r, hr⟩ := he
    omega
  obtain ⟨hm1, hkm⟩ := kempner_spec hk
  obtain ⟨_, hk1m⟩ := kempner_spec (show 1 ≤ k + 1 by omega)
  rw [← heq] at hk1m
  set m := kempner k with hm
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 1 := by omega
    rw [this, Nat.factorial_one] at hkm
    have := Nat.le_of_dvd (by norm_num) hkm
    omega
  have hnot : ¬ k ∣ (m - 1).factorial := fun h => by
    have := kempner_le (show 1 ≤ m - 1 by omega) h
    omega
  have hnot1 : ¬ (k + 1) ∣ (m - 1).factorial := fun h => by
    have := kempner_le (show 1 ≤ m - 1 by omega) h
    rw [← heq] at this
    omega
  obtain ⟨p, hp, hpk, hpm, hpv⟩ := prime_gain (by omega) hm1 hkm hnot
  obtain ⟨q, hq, hqk, hqm, hqv⟩ := prime_gain (by omega) hm1 hk1m hnot1
  have hpq : p ≠ q := by
    rintro rfl
    have : p ∣ 1 := (Nat.dvd_add_right hpk).1 hqk
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpqm : p * q ∣ m := hcop.mul_dvd_of_dvd_of_dvd hpm hqm
  have hpqle : p * q ≤ m := Nat.le_of_dvd (by omega) hpqm
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hplt : p ≤ m - 1 := by
    have : p * 2 ≤ p * q := Nat.mul_le_mul_left p hq2
    omega
  have hqlt : q ≤ m - 1 := by
    have : 2 * q ≤ p * q := Nat.mul_le_mul_right q hp2
    omega
  have hpf : 0 < (m - 1).factorial.factorization p :=
    hp.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hp.pos hplt)
  have hqf : 0 < (m - 1).factorial.factorization q :=
    hq.factorization_pos_of_dvd (Nat.factorial_ne_zero _) (Nat.dvd_factorial hq.pos hqlt)
  have hpp : p * p ∣ k := by
    rw [← pow_two]
    exact (hp.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
  have hqq : q * q ∣ k + 1 := by
    rw [← pow_two]
    exact (hq.pow_dvd_iff_le_factorization (by omega)).2 (by omega)
  have h4 : k ≠ 4 := by
    rintro rfl
    exact hk1p (by norm_num)
  have hlt : m < k := by
    have := kempner_le (show 1 ≤ k - 1 by omega) (composite_dvd_factorial_pred hk2 hkp h4)
    omega
  exact ⟨p, q, hp, hq, hpp, hqq, hpqm, hlt⟩
