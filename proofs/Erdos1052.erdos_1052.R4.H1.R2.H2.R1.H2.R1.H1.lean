import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1
import Mathlib

/-!
# No unitary perfect number has exactly four distinct prime factors

For a unitary perfect `n` the unitary prime-power parts `q = p ^ v_p(n)` satisfy
`∏ (1 + q) = 2 n`; they are at least `2` and pairwise coprime. With four parts sorted as
`a < b < c < d`, the inequality `(1 + 1/a)^4 > 2` gives `a ≤ 5`, then `b` and `c` are bounded in
the same way, and `d` is fixed by a linear equation. Every integer solution has two parts
sharing a prime factor, contradicting coprimality.
-/

namespace OMA.Helpers

theorem upd1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upd1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upd1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upd1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upd1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upd1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upd1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upd1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upd1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upd1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upd1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upd1052_pf_prod n T hT
  · intro d hd
    exact upd1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upd1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upd1052_sum_eq_prod n h.2, upd1052_sum_all n h.2, h.1]
  ring

theorem upd1052_part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h1 := Nat.one_lt_pow (upd1052_fact_ne n p hp) (Nat.mem_primeFactors.1 hp).1.one_lt
  omega

theorem upd1052_part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne

set_option maxHeartbeats 4000000 in
theorem upd1052_four_2 (b c d : ℕ) (hab : 2 < b) (hbc : b < c) (hcd : c < d)
    (cab : Nat.Coprime 2 b) (cac : Nat.Coprime 2 c) (cad : Nat.Coprime 2 d)
    (cbc : Nat.Coprime b c) (cbd : Nat.Coprime b d) (ccd : Nat.Coprime c d)
    (h : (1 + 2) * (1 + b) * (1 + c) * (1 + d) = 2 * (2 * b * c * d)) : False := by
  have hbB : b ≤ 9 := by
    by_contra hh
    have e0 : 10 * (1 + b) ≤ 11 * b := by omega
    have e1 : 11 * (1 + c) ≤ 12 * c := by omega
    have e2 : 12 * (1 + d) ≤ 13 * d := by omega
    have ee := Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2
    have hp : 0 < b*c*d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith [ee, h, hp]
  interval_cases b
  · nlinarith [h]
  · exact absurd cab (by decide)
  · have hcC : c ≤ 18 := by
      by_contra hh
      have e0 : 19 * (1 + c) ≤ 20 * c := by omega
      have e1 : 20 * (1 + d) ≤ 21 * d := by omega
      have ee := Nat.mul_le_mul e0 e1
      have hp : 0 < c*d := Nat.mul_pos (by omega) (by omega)
      nlinarith [ee, h, hp]
    interval_cases c
    · exact absurd cac (by decide)
    · omega
    · exact absurd cac (by decide)
    · omega
    · exact absurd cac (by decide)
    · have hd : d = 54 := by omega
      subst hd; exact absurd cad (by decide)
    · exact absurd cac (by decide)
    · omega
    · exact absurd cac (by decide)
    · exact absurd cbc (by decide)
    · exact absurd cac (by decide)
    · omega
    · exact absurd cac (by decide)
  · exact absurd cab (by decide)
  · have hcC : c ≤ 12 := by
      by_contra hh
      have e0 : 13 * (1 + c) ≤ 14 * c := by omega
      have e1 : 14 * (1 + d) ≤ 15 * d := by omega
      have ee := Nat.mul_le_mul e0 e1
      have hp : 0 < c*d := Nat.mul_pos (by omega) (by omega)
      nlinarith [ee, h, hp]
    interval_cases c
    · exact absurd cac (by decide)
    · have hd : d = 20 := by omega
      subst hd; exact absurd cad (by decide)
    · exact absurd cac (by decide)
    · omega
    · exact absurd cac (by decide)
  · exact absurd cab (by decide)
  · have hcC : c ≤ 10 := by
      by_contra hh
      have e0 : 11 * (1 + c) ≤ 12 * c := by omega
      have e1 : 12 * (1 + d) ≤ 13 * d := by omega
      have ee := Nat.mul_le_mul e0 e1
      have hp : 0 < c*d := Nat.mul_pos (by omega) (by omega)
      nlinarith [ee, h, hp]
    interval_cases c
    · exact absurd cac (by decide)

set_option maxHeartbeats 4000000 in
theorem upd1052_four_3 (b c d : ℕ) (hab : 3 < b) (hbc : b < c) (hcd : c < d)
    (cab : Nat.Coprime 3 b) (cac : Nat.Coprime 3 c) (cad : Nat.Coprime 3 d)
    (cbc : Nat.Coprime b c) (cbd : Nat.Coprime b d) (ccd : Nat.Coprime c d)
    (h : (1 + 3) * (1 + b) * (1 + c) * (1 + d) = 2 * (3 * b * c * d)) : False := by
  have hbB : b ≤ 6 := by
    by_contra hh
    have e0 : 7 * (1 + b) ≤ 8 * b := by omega
    have e1 : 8 * (1 + c) ≤ 9 * c := by omega
    have e2 : 9 * (1 + d) ≤ 10 * d := by omega
    have ee := Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2
    have hp : 0 < b*c*d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith [ee, h, hp]
  interval_cases b
  · have hcC : c ≤ 10 := by
      by_contra hh
      have e0 : 11 * (1 + c) ≤ 12 * c := by omega
      have e1 : 12 * (1 + d) ≤ 13 * d := by omega
      have ee := Nat.mul_le_mul e0 e1
      have hp : 0 < c*d := Nat.mul_pos (by omega) (by omega)
      nlinarith [ee, h, hp]
    interval_cases c
    · omega
    · exact absurd cac (by decide)
    · have hd : d = 20 := by omega
      subst hd; exact absurd cbd (by decide)
    · exact absurd cbc (by decide)
    · exact absurd cac (by decide)
    · exact absurd cbc (by decide)
  · have hcC : c ≤ 8 := by
      by_contra hh
      have e0 : 9 * (1 + c) ≤ 10 * c := by omega
      have e1 : 10 * (1 + d) ≤ 11 * d := by omega
      have ee := Nat.mul_le_mul e0 e1
      have hp : 0 < c*d := Nat.mul_pos (by omega) (by omega)
      nlinarith [ee, h, hp]
    interval_cases c
    · exact absurd cac (by decide)
    · omega
    · have hd : d = 9 := by omega
      subst hd; exact absurd cad (by decide)
  · exact absurd cab (by decide)

set_option maxHeartbeats 4000000 in
theorem upd1052_four_4 (b c d : ℕ) (hab : 4 < b) (hbc : b < c) (hcd : c < d)
    (cab : Nat.Coprime 4 b) (cac : Nat.Coprime 4 c) (cad : Nat.Coprime 4 d)
    (cbc : Nat.Coprime b c) (cbd : Nat.Coprime b d) (ccd : Nat.Coprime c d)
    (h : (1 + 4) * (1 + b) * (1 + c) * (1 + d) = 2 * (4 * b * c * d)) : False := by
  have hbB : b ≤ 5 := by
    by_contra hh
    have e0 : 6 * (1 + b) ≤ 7 * b := by omega
    have e1 : 7 * (1 + c) ≤ 8 * c := by omega
    have e2 : 8 * (1 + d) ≤ 9 * d := by omega
    have ee := Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2
    have hp : 0 < b*c*d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith [ee, h, hp]
  interval_cases b
  · have hcC : c ≤ 6 := by
      by_contra hh
      have e0 : 7 * (1 + c) ≤ 8 * c := by omega
      have e1 : 8 * (1 + d) ≤ 9 * d := by omega
      have ee := Nat.mul_le_mul e0 e1
      have hp : 0 < c*d := Nat.mul_pos (by omega) (by omega)
      nlinarith [ee, h, hp]
    interval_cases c
    · exact absurd cac (by decide)

set_option maxHeartbeats 4000000 in
theorem upd1052_four_5 (b c d : ℕ) (hab : 5 < b) (hbc : b < c) (hcd : c < d)
    (cab : Nat.Coprime 5 b) (cac : Nat.Coprime 5 c) (cad : Nat.Coprime 5 d)
    (cbc : Nat.Coprime b c) (cbd : Nat.Coprime b d) (ccd : Nat.Coprime c d)
    (h : (1 + 5) * (1 + b) * (1 + c) * (1 + d) = 2 * (5 * b * c * d)) : False := by
  have hbB : b ≤ 5 := by
    by_contra hh
    have e0 : 6 * (1 + b) ≤ 7 * b := by omega
    have e1 : 7 * (1 + c) ≤ 8 * c := by omega
    have e2 : 8 * (1 + d) ≤ 9 * d := by omega
    have ee := Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2
    have hp : 0 < b*c*d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    nlinarith [ee, h, hp]
  omega

theorem upd1052_four (a b c d : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (cab : Nat.Coprime a b) (cac : Nat.Coprime a c) (cad : Nat.Coprime a d)
    (cbc : Nat.Coprime b c) (cbd : Nat.Coprime b d) (ccd : Nat.Coprime c d)
    (h : (1 + a) * (1 + b) * (1 + c) * (1 + d) = 2 * (a * b * c * d)) : False := by
  have ha5 : a ≤ 5 := by
    by_contra hh
    have e0 : 6 * (1 + a) ≤ 7 * a := by omega
    have e1 : 7 * (1 + b) ≤ 8 * b := by omega
    have e2 : 8 * (1 + c) ≤ 9 * c := by omega
    have e3 : 9 * (1 + d) ≤ 10 * d := by omega
    have ee := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul e0 e1) e2) e3
    have hp : 0 < a*b*c*d := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    nlinarith [ee, h, hp]
  interval_cases a
  · exact upd1052_four_2 b c d hab hbc hcd cab cac cad cbc cbd ccd h
  · exact upd1052_four_3 b c d hab hbc hcd cab cac cad cbc cbd ccd h
  · exact upd1052_four_4 b c d hab hbc hcd cab cac cad cbc cbd ccd h
  · exact upd1052_four_5 b c d hab hbc hcd cab cac cad cbc cbd ccd h

set_option maxHeartbeats 4000000 in
theorem upd1052_four_any (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d)
    (cab : Nat.Coprime a b) (cac : Nat.Coprime a c) (cad : Nat.Coprime a d)
    (cbc : Nat.Coprime b c) (cbd : Nat.Coprime b d) (ccd : Nat.Coprime c d)
    (h : (1 + a) * (1 + b) * (1 + c) * (1 + d) = 2 * (a * b * c * d)) : False := by
  have nab : a ≠ b := by
    rintro rfl; rw [Nat.coprime_self] at cab; omega
  have nac : a ≠ c := by
    rintro rfl; rw [Nat.coprime_self] at cac; omega
  have nad : a ≠ d := by
    rintro rfl; rw [Nat.coprime_self] at cad; omega
  have nbc : b ≠ c := by
    rintro rfl; rw [Nat.coprime_self] at cbc; omega
  have nbd : b ≠ d := by
    rintro rfl; rw [Nat.coprime_self] at cbd; omega
  have ncd : c ≠ d := by
    rintro rfl; rw [Nat.coprime_self] at ccd; omega
  rcases Nat.lt_or_gt_of_ne nab with o0 | o0
  · show False
    rcases Nat.lt_or_gt_of_ne nac with o1 | o1
    · show False
      rcases Nat.lt_or_gt_of_ne nad with o2 | o2
      · show False
        rcases Nat.lt_or_gt_of_ne nbc with o3 | o3
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four a b c d (by omega) (by omega) (by omega) (by omega) cab cac cad cbc cbd ccd (by linarith [h])
            · show False
              exact upd1052_four a b d c (by omega) (by omega) (by omega) (by omega) cab cad cac cbd cbc ccd.symm (by linarith [h])
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              exact upd1052_four a d b c (by omega) (by omega) (by omega) (by omega) cad cab cac cbd.symm ccd.symm cbc (by linarith [h])
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four a c b d (by omega) (by omega) (by omega) (by omega) cac cab cad cbc.symm ccd cbd (by linarith [h])
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four a c d b (by omega) (by omega) (by omega) (by omega) cac cad cab ccd cbc.symm cbd.symm (by linarith [h])
            · show False
              exact upd1052_four a d c b (by omega) (by omega) (by omega) (by omega) cad cac cab ccd.symm cbd.symm cbc.symm (by linarith [h])
      · show False
        rcases Nat.lt_or_gt_of_ne nbc with o3 | o3
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              exact upd1052_four d a b c (by omega) (by omega) (by omega) (by omega) cad.symm cbd.symm ccd.symm cab cac cbc (by linarith [h])
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              exact upd1052_four d a c b (by omega) (by omega) (by omega) (by omega) cad.symm ccd.symm cbd.symm cac cab cbc.symm (by linarith [h])
    · show False
      rcases Nat.lt_or_gt_of_ne nad with o2 | o2
      · show False
        rcases Nat.lt_or_gt_of_ne nbc with o3 | o3
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four c a b d (by omega) (by omega) (by omega) (by omega) cac.symm cbc.symm ccd cab cad cbd (by linarith [h])
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four c a d b (by omega) (by omega) (by omega) (by omega) cac.symm ccd cbc.symm cad cab cbd.symm (by linarith [h])
            · show False
              omega
      · show False
        rcases Nat.lt_or_gt_of_ne nbc with o3 | o3
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four c d a b (by omega) (by omega) (by omega) (by omega) ccd cac.symm cbc.symm cad.symm cbd.symm cab (by linarith [h])
            · show False
              exact upd1052_four d c a b (by omega) (by omega) (by omega) (by omega) ccd.symm cad.symm cbd.symm cac.symm cbc.symm cab (by linarith [h])
  · show False
    rcases Nat.lt_or_gt_of_ne nac with o1 | o1
    · show False
      rcases Nat.lt_or_gt_of_ne nad with o2 | o2
      · show False
        rcases Nat.lt_or_gt_of_ne nbc with o3 | o3
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four b a c d (by omega) (by omega) (by omega) (by omega) cab.symm cbc cbd cac cad ccd (by linarith [h])
            · show False
              exact upd1052_four b a d c (by omega) (by omega) (by omega) (by omega) cab.symm cbd cbc cad cac ccd.symm (by linarith [h])
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
      · show False
        rcases Nat.lt_or_gt_of_ne nbc with o3 | o3
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              exact upd1052_four b d a c (by omega) (by omega) (by omega) (by omega) cbd cab.symm cbc cad.symm ccd.symm cac (by linarith [h])
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              exact upd1052_four d b a c (by omega) (by omega) (by omega) (by omega) cbd.symm cad.symm ccd.symm cab.symm cbc cac (by linarith [h])
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
    · show False
      rcases Nat.lt_or_gt_of_ne nad with o2 | o2
      · show False
        rcases Nat.lt_or_gt_of_ne nbc with o3 | o3
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four b c a d (by omega) (by omega) (by omega) (by omega) cbc cab.symm cbd cac.symm ccd cad (by linarith [h])
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four c b a d (by omega) (by omega) (by omega) (by omega) cbc.symm cac.symm ccd cab.symm cbd cad (by linarith [h])
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              omega
      · show False
        rcases Nat.lt_or_gt_of_ne nbc with o3 | o3
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four b c d a (by omega) (by omega) (by omega) (by omega) cbc cbd cab.symm ccd cac.symm cad.symm (by linarith [h])
            · show False
              exact upd1052_four b d c a (by omega) (by omega) (by omega) (by omega) cbd cbc cab.symm ccd.symm cad.symm cac.symm (by linarith [h])
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              omega
            · show False
              exact upd1052_four d b c a (by omega) (by omega) (by omega) (by omega) cbd.symm ccd.symm cad.symm cbc cab.symm cac.symm (by linarith [h])
        · show False
          rcases Nat.lt_or_gt_of_ne nbd with o4 | o4
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four c b d a (by omega) (by omega) (by omega) (by omega) cbc.symm ccd cac.symm cbd cab.symm cad.symm (by linarith [h])
            · show False
              omega
          · show False
            rcases Nat.lt_or_gt_of_ne ncd with o5 | o5
            · show False
              exact upd1052_four c d b a (by omega) (by omega) (by omega) (by omega) ccd cbc.symm cac.symm cbd.symm cad.symm cab.symm (by linarith [h])
            · show False
              exact upd1052_four d c b a (by omega) (by omega) (by omega) (by omega) ccd.symm cbd.symm cad.symm cbc.symm cac.symm cab.symm (by linarith [h])

theorem upd1052_main : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1.H1 := by
  intro n hn hk
  have hf := upd1052_formula n hn
  have hnp := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  obtain ⟨p, t, hpt, hPt, ht⟩ := Finset.card_eq_succ.1 (show n.primeFactors.card = 3 + 1 from hk)
  obtain ⟨q, r, s, hqr, hqs, hrs, hT⟩ := Finset.card_eq_three.1 ht
  rw [hT] at hpt hPt
  have hP : n.primeFactors = {p, q, r, s} := hPt.symm
  have hpq : p ≠ q := by rintro rfl; simp at hpt
  have hpr : p ≠ r := by rintro rfl; simp at hpt
  have hps : p ≠ s := by rintro rfl; simp at hpt
  have hpP : p ∈ n.primeFactors := by rw [hP]; simp
  have hqP : q ∈ n.primeFactors := by rw [hP]; simp
  have hrP : r ∈ n.primeFactors := by rw [hP]; simp
  have hsP : s ∈ n.primeFactors := by rw [hP]; simp
  apply upd1052_four_any _ _ _ _ (upd1052_part_ge n p hpP) (upd1052_part_ge n q hqP)
    (upd1052_part_ge n r hrP) (upd1052_part_ge n s hsP) (upd1052_part_cop n p q hpP hqP hpq)
    (upd1052_part_cop n p r hpP hrP hpr) (upd1052_part_cop n p s hpP hsP hps)
    (upd1052_part_cop n q r hqP hrP hqr) (upd1052_part_cop n q s hqP hsP hqs)
    (upd1052_part_cop n r s hrP hsP hrs)
  have h1 : p ∉ ({q, r, s} : Finset ℕ) := by simp [hpq, hpr, hps]
  have h2 : q ∉ ({r, s} : Finset ℕ) := by simp [hqr, hqs]
  rw [hP, Finset.prod_insert h1, Finset.prod_insert h2, Finset.prod_pair hrs] at hf hnp
  linarith [hf, hnp]

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1_H2_R1.H1 := OMA.Helpers.upd1052_main
-- Re-run after the statement or reduction merged upstream.
