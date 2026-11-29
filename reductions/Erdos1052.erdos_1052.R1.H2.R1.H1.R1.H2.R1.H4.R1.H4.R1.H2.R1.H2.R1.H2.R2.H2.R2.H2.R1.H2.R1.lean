import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R2.H2.R2.H2.R1.H2
-- Credit: @ALavault

/-!
The target asks, for each odd prime r other than p, for one power r^(t+1) such that
fits (p^2*r^(t+1)) fails. This file proves it for every r except r = 1 or 3 mod 8
(with r different from 3), which are left as H1 and H2.

* If d divides D with D/d odd, then 4^d+1 divides 4^D+1, so one bad prime of 4^d+1
  refutes fits D. A bad prime is an odd prime q outside E with 5 | q+1, or with
  3 | q+1 and q different from 5.
* Aurifeuillean factorization: for m = 8k+5 put x = 16^k. Then
  4^m+1 = (32x^2-8x+1)(32x^2+8x+1), and the second factor is 2 mod 3 and prime to 5.
  For m = 8k+7, 4^m+1 = (128x^2-16x+1)(128x^2+16x+1), and the first factor is
  2 mod 3 and prime to 5. That factor has a prime divisor q = 2 mod 3 with q odd and
  q different from 5. The members of E that are 2 mod 3 and can divide 4^m+1 are
  41, 53, 137 and 173, and only when 5, 13, 17 or 43 divides m. So q is bad.
* p = 3 mod 8 gives p^2 = 1 mod 8, so p^2*r = r mod 8. Hence every prime r = 5 or 7 mod 8
  outside {5, 13} is handled with t = 0.
* Explicit certificates: r = 3, t = 1 (109 | 4^9+1 and 5 | 110); r = 5, t = 1
  (101 | 4^25+1 and 3 | 102); r = 13, t = 0 (1613 | 4^13+1 and 3 | 1614).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

open Finset

/-- The residual class r = 1 mod 8. -/
def H1 : Prop :=
  let E := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
  let fits := fun d : ℕ => ∃ S : Finset ℕ,
    (∀ q ∈ S, ¬ 5 ∣ q+1 ∧ (3 ∣ q+1 → q = 5)) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ E → q ∣ 4^d+1 → q ∈ S) ∧
    (∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ E → r ∣ q+1 → r ∈ S)
  ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 → fits p → fits (p^2) →
    ∀ r : ℕ, r.Prime → r % 8 = 1 → r ≠ p → ∃ t : ℕ, ¬ fits (p^2*r^(t+1))

/-- The residual class r = 3 mod 8, apart from r = 3. -/
def H2 : Prop :=
  let E := ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ)
  let fits := fun d : ℕ => ∃ S : Finset ℕ,
    (∀ q ∈ S, ¬ 5 ∣ q+1 ∧ (3 ∣ q+1 → q = 5)) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ E → q ∣ 4^d+1 → q ∈ S) ∧
    (∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ E → r ∣ q+1 → r ∈ S)
  ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 3 → fits p → fits (p^2) →
    ∀ r : ℕ, r.Prime → r % 8 = 3 → 3 < r → r ≠ p → ∃ t : ℕ, ¬ fits (p^2*r^(t+1))

/-- One bad prime of 4^d+1 refutes fits d. -/
lemma not_fits_of_bad (d q : ℕ) (hq : q.Prime) (h2 : q ≠ 2)
    (hE : q ∉ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (hdvd : q ∣ 4^d+1) (hbad : 5 ∣ q+1 ∨ (3 ∣ q+1 ∧ q ≠ 5)) :
    ¬ ∃ S : Finset ℕ,
      (∀ q ∈ S, ¬ 5 ∣ q+1 ∧ (3 ∣ q+1 → q = 5)) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 →
        q ∉ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →
        q ∣ 4^d+1 → q ∈ S) ∧
      (∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 →
        r ∉ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) →
        r ∣ q+1 → r ∈ S) := by
  rintro ⟨S, stop, root, -⟩
  have hs := stop q (root q hq h2 hE hdvd)
  rcases hbad with h | ⟨h3, h5⟩
  · exact hs.1 h
  · exact h5 (hs.2 h3)

/-- 4^d+1 divides 4^(d*n)+1 for odd n. -/
lemma four_pow_dvd (d n : ℕ) (hn : Odd n) : 4^d + 1 ∣ 4^(d*n) + 1 := by
  have h := Odd.nat_add_dvd_pow_add_pow (4^d) 1 hn
  rwa [one_pow, ← pow_mul] at h

/-- A number that is 2 mod 3 has a prime factor that is 2 mod 3. -/
lemma exists_prime_mod_three (n : ℕ) (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn1 : n ≠ 1 := by omega
    have hpp : n.minFac.Prime := Nat.minFac_prime hn1
    have hpd : n.minFac ∣ n := Nat.minFac_dvd n
    by_cases h : n.minFac % 3 = 2
    · exact ⟨n.minFac, hpp, hpd, h⟩
    · have h0 : n.minFac % 3 ≠ 0 := by
        intro h0
        have h3 : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hpd
        omega
      have h1 : n.minFac % 3 = 1 := by omega
      obtain ⟨m, hmn⟩ := hpd
      have hm : m % 3 = 2 := by
        have e := hn
        rw [hmn, Nat.mul_mod, h1, one_mul, Nat.mod_mod] at e
        exact e
      have hm0 : 0 < m := by omega
      have hone : 1 < n.minFac := hpp.one_lt
      have hlt : m < n := by rw [hmn]; nlinarith
      obtain ⟨q, hq, hqd, hq3⟩ := ih m hlt hm
      exact ⟨q, hq, hmn ▸ hqd.mul_left _, hq3⟩

lemma four_pow_mod_period (e k m : ℕ) (he : 1 < e) (hk : 4^k % e = 1) :
    4^m % e = 4^(m % k) % e := by
  have h1 : (4^k)^(m/k) % e = 1 := by
    rw [Nat.pow_mod, hk, one_pow, Nat.mod_eq_of_lt he]
  conv_lhs => rw [← Nat.div_add_mod m k, pow_add, pow_mul, Nat.mul_mod, h1, one_mul, Nat.mod_mod]

/-- The members of E that are 2 mod 3 do not divide 4^m+1 when m avoids 5, 13, 17, 43. -/
lemma not_dvd_of_mem_E (m q : ℕ)
    (hq : q ∈ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ))
    (hq3 : q % 3 = 2) (hd : q ∣ 4^m + 1)
    (h5 : ¬ 5 ∣ m) (h13 : ¬ 13 ∣ m) (h17 : ¬ 17 ∣ m) (h43 : ¬ 43 ∣ m) : False := by
  have hq1 : 1 < q := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    omega
  have hmod : 4^m % q = q - 1 := by
    have h0 : (4^m % q + 1 % q) % q = 0 := by
      rw [← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mod_eq_of_lt hq1] at h0
    have hlt : 4^m % q < q := Nat.mod_lt _ (by omega)
    rcases Nat.lt_or_ge (4^m % q + 1) q with h | h
    · rw [Nat.mod_eq_of_lt h] at h0
      omega
    · omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num at hq3
  · rw [four_pow_mod_period 23 11 m (by norm_num) (by norm_num)] at hmod
    have tab : ∀ i < 11, 4^i % 23 ≠ 22 := by decide
    exact tab (m % 11) (Nat.mod_lt _ (by norm_num)) hmod
  · rw [four_pow_mod_period 41 10 m (by norm_num) (by norm_num)] at hmod
    have tab : ∀ i < 10, 4^i % 41 = 40 → i = 5 := by decide
    have := tab (m % 10) (Nat.mod_lt _ (by norm_num)) hmod
    omega
  · rw [four_pow_mod_period 53 26 m (by norm_num) (by norm_num)] at hmod
    have tab : ∀ i < 26, 4^i % 53 = 52 → i = 13 := by decide
    have := tab (m % 26) (Nat.mod_lt _ (by norm_num)) hmod
    omega
  · rw [four_pow_mod_period 71 35 m (by norm_num) (by norm_num)] at hmod
    have tab : ∀ i < 35, 4^i % 71 ≠ 70 := by decide
    exact tab (m % 35) (Nat.mod_lt _ (by norm_num)) hmod
  · rw [four_pow_mod_period 83 41 m (by norm_num) (by norm_num)] at hmod
    have tab : ∀ i < 41, 4^i % 83 ≠ 82 := by decide
    exact tab (m % 41) (Nat.mod_lt _ (by norm_num)) hmod
  · rw [four_pow_mod_period 137 34 m (by norm_num) (by norm_num)] at hmod
    have tab : ∀ i < 34, 4^i % 137 = 136 → i = 17 := by decide
    have := tab (m % 34) (Nat.mod_lt _ (by norm_num)) hmod
    omega
  · rw [four_pow_mod_period 173 86 m (by norm_num) (by norm_num)] at hmod
    have tab : ∀ i < 86, 4^i % 173 = 172 → i = 43 := by decide
    have := tab (m % 86) (Nat.mod_lt _ (by norm_num)) hmod
    omega

/-- m = 8k+5: the factor 32x^2+8x+1 (x = 16^k) of 4^m+1 is 2 mod 3 and prime to 5. -/
lemma aurifeuille_five (k : ℕ) : ∃ K, K ∣ 4^(8*k+5) + 1 ∧ K % 3 = 2 ∧ K % 5 ≠ 0 := by
  have hx3 : (16^k) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hx5 : (16^k) % 5 = 1 := by rw [Nat.pow_mod]; norm_num
  have hpow : 4^(8*k+5) = 1024 * ((16^k)^2)^2 := by
    have e1 : (((16:ℕ)^k)^2)^2 = 65536^k := by
      rw [← pow_mul, ← pow_mul, show k*(2*2) = 4*k by ring, pow_mul]
      norm_num
    have e2 : (4:ℕ)^(8*k+5) = 1024 * 65536^k := by
      rw [pow_add, pow_mul]
      ring
    rw [e1, e2]
  generalize 16^k = x at hx3 hx5 hpow
  have hy3 : (x^2) % 3 = 1 := by rw [Nat.pow_mod, hx3]
  have hy5 : (x^2) % 5 = 1 := by rw [Nat.pow_mod, hx5]
  have hle : 8*x ≤ 32*x^2 + 1 := by nlinarith
  refine ⟨32*x^2 + 8*x + 1, ⟨32*x^2 + 1 - 8*x, ?_⟩, ?_, ?_⟩
  · rw [hpow]
    zify [hle]
    ring
  · generalize x^2 = y at hy3 hle ⊢
    omega
  · generalize x^2 = y at hy5 hle ⊢
    omega

/-- m = 8k+7: the factor 128x^2-16x+1 (x = 16^k) of 4^m+1 is 2 mod 3 and prime to 5. -/
lemma aurifeuille_seven (k : ℕ) : ∃ K, K ∣ 4^(8*k+7) + 1 ∧ K % 3 = 2 ∧ K % 5 ≠ 0 := by
  have hx3 : (16^k) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have hx5 : (16^k) % 5 = 1 := by rw [Nat.pow_mod]; norm_num
  have hpow : 4^(8*k+7) = 16384 * ((16^k)^2)^2 := by
    have e1 : (((16:ℕ)^k)^2)^2 = 65536^k := by
      rw [← pow_mul, ← pow_mul, show k*(2*2) = 4*k by ring, pow_mul]
      norm_num
    have e2 : (4:ℕ)^(8*k+7) = 16384 * 65536^k := by
      rw [pow_add, pow_mul]
      ring
    rw [e1, e2]
  generalize 16^k = x at hx3 hx5 hpow
  have hy3 : (x^2) % 3 = 1 := by rw [Nat.pow_mod, hx3]
  have hy5 : (x^2) % 5 = 1 := by rw [Nat.pow_mod, hx5]
  have hle : 16*x ≤ 128*x^2 + 1 := by nlinarith
  refine ⟨128*x^2 + 1 - 16*x, ⟨128*x^2 + 16*x + 1, ?_⟩, ?_, ?_⟩
  · rw [hpow]
    zify [hle]
    ring
  · generalize x^2 = y at hy3 hle ⊢
    omega
  · generalize x^2 = y at hy5 hle ⊢
    omega

/-- For m = 5 or 7 mod 8 avoiding 5, 13, 17, 43, 4^m+1 has a bad prime. -/
lemma bad_prime (m : ℕ) (h8 : m % 8 = 5 ∨ m % 8 = 7)
    (h5 : ¬ 5 ∣ m) (h13 : ¬ 13 ∣ m) (h17 : ¬ 17 ∣ m) (h43 : ¬ 43 ∣ m) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧
      q ∉ ({23, 37, 41, 53, 61, 71, 79, 83, 97, 137, 139, 157, 173, 199, 229, 331} : Finset ℕ) ∧
      q ∣ 4^m+1 ∧ (3 ∣ q+1 ∧ q ≠ 5) := by
  obtain ⟨K, hK, hK3, hK5⟩ : ∃ K, K ∣ 4^m+1 ∧ K % 3 = 2 ∧ K % 5 ≠ 0 := by
    rcases h8 with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, m = 8*k+5 := ⟨m/8, by omega⟩
      exact aurifeuille_five k
    · obtain ⟨k, rfl⟩ : ∃ k, m = 8*k+7 := ⟨m/8, by omega⟩
      exact aurifeuille_seven k
  obtain ⟨q, hq, hqK, hq3⟩ := exists_prime_mod_three K hK3
  have hqN : q ∣ 4^m+1 := hqK.trans hK
  refine ⟨q, hq, ?_, ?_, hqN, by omega, ?_⟩
  · rintro rfl
    have hm : m ≠ 0 := by omega
    have h2 : (4^m + 1) % 2 = 1 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num [zero_pow hm]
    have h0 := Nat.mod_eq_zero_of_dvd hqN
    omega
  · intro hE
    exact not_dvd_of_mem_E m q hE hq3 hqN h5 h13 h17 h43
  · rintro rfl
    exact hK5 (Nat.mod_eq_zero_of_dvd hqK)

/-- A prime l other than p and r does not divide p^2*r. -/
lemma not_dvd_sq_mul (l p r : ℕ) (hl : l.Prime) (hp : p.Prime) (hr : r.Prime)
    (hlp : l ≠ p) (hlr : l ≠ r) : ¬ l ∣ p^2*r := by
  intro h
  rcases (Nat.Prime.dvd_mul hl).mp h with h | h
  · exact hlp ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow h))
  · exact hlr ((Nat.prime_dvd_prime_iff_eq hl hr).mp h)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1.H2
  intro E fits p hp hlarge h8 hfp hfp2 r hr hr2 hrp
  have hpodd : Odd (p^2) := (Nat.odd_iff.mpr (by omega)).pow
  have hp2 : p^2 % 8 = 1 := by rw [Nat.pow_mod, h8]
  have hrodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · omega
    · exact h
  by_cases r3 : r = 3
  · subst r3
    refine ⟨1, ?_⟩
    have hd : 109 ∣ 4^(p^2*3^(1+1)) + 1 := by
      rw [show p^2*3^(1+1) = 9*p^2 by ring]
      exact (show 109 ∣ 4^9+1 by norm_num).trans (four_pow_dvd 9 (p^2) hpodd)
    exact not_fits_of_bad _ 109 (by norm_num) (by norm_num) (by decide) hd (Or.inl (by norm_num))
  by_cases r5 : r = 5
  · subst r5
    refine ⟨1, ?_⟩
    have hd : 101 ∣ 4^(p^2*5^(1+1)) + 1 := by
      rw [show p^2*5^(1+1) = 25*p^2 by ring]
      exact (show 101 ∣ 4^25+1 by norm_num).trans (four_pow_dvd 25 (p^2) hpodd)
    exact not_fits_of_bad _ 101 (by norm_num) (by norm_num) (by decide) hd
      (Or.inr ⟨by norm_num, by norm_num⟩)
  by_cases r13 : r = 13
  · subst r13
    refine ⟨0, ?_⟩
    have hd : 1613 ∣ 4^(p^2*13^(0+1)) + 1 := by
      rw [show p^2*13^(0+1) = 13*p^2 by ring]
      exact (show 1613 ∣ 4^13+1 by norm_num).trans (four_pow_dvd 13 (p^2) hpodd)
    exact not_fits_of_bad _ 1613 (by norm_num) (by norm_num) (by decide) hd
      (Or.inr ⟨by norm_num, by norm_num⟩)
  have hcases : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  rcases hcases with h | h | h
  · exact h1 p hp hlarge h8 hfp hfp2 r hr h hrp
  · exact h2 p hp hlarge h8 hfp hfp2 r hr h (by omega) hrp
  · refine ⟨0, ?_⟩
    rw [zero_add, pow_one]
    have hm8 : (p^2*r) % 8 = 5 ∨ (p^2*r) % 8 = 7 := by
      rw [Nat.mul_mod, hp2, one_mul, Nat.mod_mod]
      omega
    obtain ⟨q, hq, hq2, hqE, hqd, hq3⟩ := bad_prime (p^2*r) hm8
      (not_dvd_sq_mul 5 p r (by norm_num) hp hr (by omega) (Ne.symm r5))
      (not_dvd_sq_mul 13 p r (by norm_num) hp hr (by omega) (Ne.symm r13))
      (not_dvd_sq_mul 17 p r (by norm_num) hp hr (by omega) (by omega))
      (not_dvd_sq_mul 43 p r (by norm_num) hp hr (by omega) (by omega))
    exact not_fits_of_bad _ q hq hq2 hqE hqd (Or.inr hq3)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
