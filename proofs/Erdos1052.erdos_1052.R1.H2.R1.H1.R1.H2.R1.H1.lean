import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Bounds the exponent of two when five squared is the only repeated odd prime power.
The odd and two-mod-four branches reuse the merged proofs by @aroth01, whose
checker also underlies the new certificate. The four-divides branch uses the
weight reduction by @ChristFollower873461 in PR 39683. The new leaf inequality
and the kernel-checked certificate close the two hypotheses of that reduction.
-/



-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @aroth01


open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen mersenne_bound
  two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq B_anti one_add_le_B
  three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup)

/-- A prime dividing `2 ^ a + 1` with `a` odd is `1` or `3` mod `8`, because `-2` is a square
modulo it. -/
theorem o25_prime_dvd_two_pow_odd_add_one {P a : ℕ} (hP : P.Prime) (ha : Odd a)
    (h : P ∣ 2 ^ a + 1) : P % 8 = 1 ∨ P % 8 = 3 := by
  have := Fact.mk hP
  obtain ⟨k, rfl⟩ := ha
  have hP2 : P ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (2 * k + 1) := dvd_pow_self 2 (by omega)
    exact absurd ((Nat.dvd_add_right h2).mp h) (by norm_num)
  have hz : (2 : ZMod P) ^ (2 * k + 1) + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ (2 * k + 1) + 1) P).mpr h
    simpa using this
  have hsq : IsSquare (-2 : ZMod P) := by
    refine ⟨(2 : ZMod P) ^ (k + 1), ?_⟩
    linear_combination (-2 : ZMod P) * hz
  exact (ZMod.exists_sq_eq_neg_two_iff hP2).mp hsq

/-- A product of numbers that are `1` mod `8` is `1` mod `8`. -/
theorem o25_list_prod_mod_eight_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 8 = 1) → l.prod % 8 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_eight_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

/-- If `n` is `3` mod `8` and all its prime factors are `1` or `3` mod `8`, one of them is `3`. -/
theorem o25_exists_prime_three_mod_eight {n : ℕ} (hn : n % 8 = 3)
    (h : ∀ p, p.Prime → p ∣ n → p % 8 = 1 ∨ p % 8 = 3) : ∃ p, p.Prime ∧ p ∣ n ∧ p % 8 = 3 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_eight_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    rcases h p hpp hd with h1 | h3
    · exact h1
    · exact absurd h3 (hcon p hpp hd))
  rw [Nat.prod_primeFactorsList hn0] at key
  omega

/-- `9 ∣ 2 ^ a + 1` forces `3 ∣ a`. -/
theorem o25_not_nine_dvd_two_pow_add_one {a : ℕ} (h3 : ¬ 3 ∣ a) : ¬ 9 ∣ 2 ^ a + 1 := by
  intro h
  have key : (2 ^ a) % 9 = (2 ^ (a % 6)) % 9 := by
    conv_lhs => rw [← Nat.div_add_mod a 6, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h9 : (2 ^ a + 1) % 9 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, key] at h9
  have hlt : a % 6 < 6 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : a % 6 <;> first | (norm_num at h9; done) | omega

/-- Step 1 of the argument for Erdős 1052 with `a` odd: if `a ≥ 3` is odd and `3 ∤ a`, then
`2 ^ a + 1` has a prime factor `P ≠ 3` with `P % 8 = 3`. -/
theorem o25_exists_root_three_mod_eight {a : ℕ} (ha : Odd a) (ha3 : 3 ≤ a) (h3 : ¬ 3 ∣ a) :
    ∃ P, P.Prime ∧ P ∣ 2 ^ a + 1 ∧ P ≠ 3 ∧ P % 8 = 3 := by
  have hmod3 : ∀ k : ℕ, 2 ^ (2 * k + 1) % 3 = 2 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, pow_add, show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega
  have hdiv : 3 ∣ 2 ^ a + 1 := by
    obtain ⟨k, rfl⟩ := ha
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod3 k]
  obtain ⟨M, hM⟩ := hdiv
  have h8 : (2 ^ a + 1) % 8 = 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, a = j + 3 := ⟨a - 3, by omega⟩
    rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    omega
  have hM8 : M % 8 = 3 := by omega
  have hM3 : ¬ 3 ∣ M := by
    rintro ⟨t, rfl⟩
    exact o25_not_nine_dvd_two_pow_add_one h3 ⟨t, by rw [hM]; ring⟩
  obtain ⟨P, hP, hPM, hP8⟩ := o25_exists_prime_three_mod_eight hM8 (fun p hp hd => by
    have hd' : p ∣ 2 ^ a + 1 := by rw [hM]; exact Dvd.dvd.mul_left hd 3
    exact o25_prime_dvd_two_pow_odd_add_one hp ha hd')
  refine ⟨P, hP, by rw [hM]; exact Dvd.dvd.mul_left hPM 3, ?_, hP8⟩
  rintro rfl
  exact hM3 hPM


/-- The product of a finset of distinct primes is not divisible by the square of any prime. -/
lemma o25_not_sq_dvd_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime) :
    ¬ q ^ 2 ∣ ∏ p ∈ S, p := by
  classical
  intro h
  by_cases hqS : q ∈ S
  · rw [← Finset.mul_prod_erase S (fun p => p) hqS] at h
    have h' : q ∣ ∏ p ∈ S.erase q, p := by
      have : q * q ∣ q * ∏ p ∈ S.erase q, p := by simpa [pow_two] using h
      exact (Nat.mul_dvd_mul_iff_left hq.pos).mp this
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp h'
    exact (Finset.ne_of_mem_erase hp)
      ((Nat.prime_dvd_prime_iff_eq hq (hS p (Finset.mem_of_mem_erase hp))).mp hqp).symm
  · obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp
      ((dvd_pow_self q two_ne_zero).trans h)
    exact hqS (((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp hqp) ▸ hp)

/-- An odd prime other than `5` dividing the left side of (E) is a simple prime. -/
theorem o25_prime_dvd_lhs_mem {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr5 : r ≠ 5)
    (hd : r ∣ (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1)) : r ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) hr2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).mp (hr.dvd_of_dvd_pow h)) hr5
  · obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hP p hp).1).mp hrp]

/-- `3` has a single source: if `3 ∣ 2 ^ m + 1`, no simple prime `q` has `3 ∣ q + 1`. -/
theorem o25_no_three_dvd_succ {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (h3 : 3 ∣ 2 ^ m + 1) {q : ℕ} (hq : q ∈ P) : ¬ 3 ∣ q + 1 := by
  intro hq3
  have h1 : 3 ^ 2 ∣ (2 ^ m + 1) * ∏ p ∈ P, (p + 1) := by
    rw [pow_two]
    exact Nat.mul_dvd_mul h3 (hq3.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hq))
  have h9 : 3 ^ 2 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by
    rw [← E, show (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1)
      = ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) * (1 + 5 ^ 2) by ring]
    exact h1.mul_right _
  have hcop : Nat.Coprime (3 ^ 2) (2 ^ (m + 1) * 5 ^ 2) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by norm_num)
    · exact Nat.Coprime.pow_right _ (by norm_num)
  exact o25_not_sq_dvd_prod_primes (fun p hp => (hP p hp).1) Nat.prime_three
    (hcop.dvd_of_dvd_mul_left h9)

/-- A product of numbers that are `1` mod `3` is `1` mod `3`. -/
theorem o25_list_prod_mod_three_eq_one : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := o25_list_prod_mod_three_eq_one l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

/-- A number that is `2` mod `3` has a prime factor that is `2` mod `3`. -/
theorem o25_exists_prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra hcon
  push Not at hcon
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have key := o25_list_prod_mod_three_eq_one n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega

/-- Steps 1 and 2: for `m` odd, `m ≥ 3`, `3 ∤ m`, equation (E) forces a simple prime `Q`
dividing `2 ^ m + 1` with `Q ≡ 19 (mod 120)`; in particular `5 ∣ Q + 1`. -/
theorem o25_root_mod_120 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : Odd m) (hm3 : 3 ≤ m) (h3 : ¬ 3 ∣ m) :
    ∃ Q ∈ P, Q ∣ 2 ^ m + 1 ∧ Q % 120 = 19 := by
  obtain ⟨Q, hQ, hQd, hQ3, hQ8⟩ := o25_exists_root_three_mod_eight hm hm3 h3
  have h3d : 3 ∣ 2 ^ m + 1 := by simpa using Odd.nat_add_dvd_pow_add_pow 2 1 hm
  have hQP : Q ∈ P :=
    o25_prime_dvd_lhs_mem hP E hQ (by omega) (by omega) ((hQd.mul_right _).mul_right _)
  have hQ1 : Q % 3 = 1 := by
    have hns := o25_no_three_dvd_succ hP E h3d hQP
    have hQ0 : Q % 3 ≠ 0 := by
      intro h0
      exact hQ3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hQ).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
    omega
  obtain ⟨t, ht⟩ : ∃ t, Q + 1 = 4 * t := ⟨(Q + 1) / 4, by omega⟩
  have ht3 : t % 3 = 2 := by omega
  have htodd : t % 2 = 1 := by omega
  obtain ⟨r, hr, hrt, hr3⟩ := o25_exists_prime_two_mod_three ht3
  have hr2 : r ≠ 2 := by
    rintro rfl
    omega
  have hr5 : r = 5 := by
    by_contra h5
    have hrQ : r ∣ Q + 1 := hrt.trans ⟨4, by rw [ht]; ring⟩
    have hrl : r ∣ (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) :=
      Dvd.dvd.mul_left (hrQ.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hQP)) _
    have hrP : r ∈ P := o25_prime_dvd_lhs_mem hP E hr hr2 h5 hrl
    exact o25_no_three_dvd_succ hP E h3d hrP (by omega)
  subst hr5
  refine ⟨Q, hQP, hQd, ?_⟩
  obtain ⟨s, rfl⟩ := hrt
  omega


/-- `19 ∣ 2 ^ m + 1` forces `m ≡ 9 (mod 18)`, hence `3 ∣ m`. -/
theorem o25_three_dvd_of_nineteen_dvd {m : ℕ} (h : 19 ∣ 2 ^ m + 1) : 3 ∣ m := by
  have key : (2 ^ m) % 19 = (2 ^ (m % 18)) % 19 := by
    conv_lhs => rw [← Nat.div_add_mod m 18, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h19 : (2 ^ m + 1) % 19 = 0 := Nat.mod_eq_zero_of_dvd h
  rw [Nat.add_mod, key] at h19
  have hlt : m % 18 < 18 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : m % 18 <;> first | (norm_num at h19; done) | omega

/-- Steps 1 to 3 (first half): the root `Q ≡ 19 (mod 120)` is not `19`, so `Q ≥ 139`. -/
theorem o25_root_ge_139 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : Odd m) (hm3 : 3 ≤ m) (h3 : ¬ 3 ∣ m) :
    ∃ Q ∈ P, Q ∣ 2 ^ m + 1 ∧ Q % 120 = 19 ∧ 139 ≤ Q := by
  obtain ⟨Q, hQP, hQd, hQ120⟩ := o25_root_mod_120 hP E hm hm3 h3
  have hQ19 : Q ≠ 19 := by
    rintro rfl
    exact h3 (o25_three_dvd_of_nineteen_dvd hQd)
  exact ⟨Q, hQP, hQd, hQ120, by omega⟩


/-- `13` is a simple prime: it divides `1 + 5 ^ 2`. -/
theorem o25_thirteen_mem {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p) :
    13 ∈ P :=
  o25_prime_dvd_lhs_mem hP E (by norm_num) (by norm_num) (by norm_num)
    (Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num : 13 ∣ 1 + 5 ^ 2) _) _)

/-- `7` has a single source, `13 + 1`: no other simple prime `q` has `7 ∣ q + 1`. -/
theorem o25_no_seven_dvd_succ {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    {q : ℕ} (hq : q ∈ P) (hq13 : q ≠ 13) : ¬ 7 ∣ q + 1 := by
  classical
  intro h7
  have h13 := o25_thirteen_mem hP E
  have hprod : (13 + 1) * (q + 1) ∣ ∏ p ∈ P, (p + 1) := by
    rw [← Finset.mul_prod_erase P (fun p => p + 1) h13]
    exact Nat.mul_dvd_mul_left _
      (Finset.dvd_prod_of_mem (fun p => p + 1) (Finset.mem_erase.mpr ⟨hq13, hq⟩))
  have h49 : 7 ^ 2 ∣ ∏ p ∈ P, (p + 1) := by
    have h77 : 7 * 7 ∣ (13 + 1) * (q + 1) := Nat.mul_dvd_mul (by norm_num) h7
    rw [pow_two]
    exact h77.trans hprod
  have h49' : 7 ^ 2 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by
    rw [← E]
    exact Dvd.dvd.mul_left h49 _
  have hcop : Nat.Coprime (7 ^ 2) (2 ^ (m + 1) * 5 ^ 2) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by norm_num)
    · exact Nat.Coprime.pow_right _ (by norm_num)
  exact o25_not_sq_dvd_prod_primes (fun p hp => (hP p hp).1) (by norm_num)
    (hcop.dvd_of_dvd_mul_left h49')

/-- Steps 1 to 3: for `m` odd, `m ≥ 3`, `3 ∤ m`, equation (E) forces a simple prime `Q` with
`Q ∣ 2 ^ m + 1`, `Q ≡ 19 (mod 120)` and `Q ≥ 379`. -/
theorem o25_root_ge_379 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : Odd m) (hm3 : 3 ≤ m) (h3 : ¬ 3 ∣ m) :
    ∃ Q ∈ P, Q ∣ 2 ^ m + 1 ∧ Q % 120 = 19 ∧ 379 ≤ Q := by
  obtain ⟨Q, hQP, hQd, hQ120, hQ139⟩ := o25_root_ge_139 hP E hm hm3 h3
  have hQprime := (hP Q hQP).1
  have h139 : Q ≠ 139 := by
    rintro rfl
    exact o25_no_seven_dvd_succ hP E hQP (by norm_num) (by norm_num)
  have h259 : Q ≠ 259 := by
    rintro rfl
    exact absurd hQprime (by norm_num)
  exact ⟨Q, hQP, hQd, hQ120, by omega⟩

/-- Prime divisors of the core `5 ^ 2`. -/
theorem o25_hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ 2 → c ∈ ({5} : Finset ℕ) := fun c hc hd =>
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow hd))

/-- The weights. Along a kept edge `p -> c` (`c` the least odd prime factor of `p + 1` other
than `5`) they satisfy `(1 + 1 / c) * w p ≤ w c`; elsewhere `w x = (x + 1) / (x - 1)`. -/
def o25_bw (x : ℕ) : ℚ :=
  if x = 3 then 4 / 3
  else if x = 7 then 16 / 13
  else if x = 13 then 14 / 13
  else if x = 19 then 800 / 729
  else if x = 37 then 760 / 729
  else if x = 73 then 740 / 729
  else if x = 31 then 256 / 243
  else if x = 61 then 248 / 243
  else if x = 127 then 1280 / 1269
  else ((x : ℚ) + 1) / ((x : ℚ) - 1)

theorem o25_bw_of_ne {x : ℕ} (h1 : x ≠ 3) (h2 : x ≠ 7) (h3 : x ≠ 13) (h4 : x ≠ 19) (h5 : x ≠ 37)
    (h6 : x ≠ 73) (h7 : x ≠ 31) (h8 : x ≠ 61) (h9 : x ≠ 127) :
    o25_bw x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  unfold o25_bw
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_neg h9]

theorem o25_bw_big {x : ℕ} (h : 127 < x) : o25_bw x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
  o25_bw_of_ne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem o25_bw_special {x : ℕ} (h : o25_bw x ≠ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    x = 3 ∨ x = 7 ∨ x = 13 ∨ x = 19 ∨ x = 37 ∨ x = 73 ∨ x = 31 ∨ x = 61 ∨ x = 127 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcon
  exact h (o25_bw_of_ne h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem o25_bw_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ o25_bw p ∧ o25_bw p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : o25_bw p = ((p : ℚ) + 1) / ((p : ℚ) - 1)
  · rw [h]
    exact ⟨one_add_le_B hp, le_refl _⟩
  · rcases o25_bw_special h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [o25_bw]

/-- A kept parent beyond `T > 127` carries the default weight, bounded by its value at `T`. -/
theorem o25_step_big {c T p : ℕ} (hT : 127 < T) (hTp : T ≤ p)
    (hnum : (1 + 1 / (c : ℚ)) * (((T : ℚ) + 1) / ((T : ℚ) - 1)) ≤ o25_bw c) :
    (1 + 1 / (c : ℚ)) * o25_bw p ≤ o25_bw c := by
  rw [o25_bw_big (by omega)]
  exact (mul_le_mul_of_nonneg_left (B_anti (by omega) hTp) (by positivity)).trans hnum

/-- The kept parents of `19`: `37`, or at least `151`. -/
theorem o25_next19 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c') :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `37`: `73`, or at least `739`. -/
theorem o25_next37 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 37 ≤ c') :
    p = 73 ∨ 739 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `73` are at least `1459`. -/
theorem o25_next73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 73 ≤ c') :
    1459 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `31`: `61`, or at least `619`. -/
theorem o25_next31 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    p = 61 ∨ 619 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `61` are at least `487`. -/
theorem o25_next61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 61 ≤ c') :
    487 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `127` are at least `2539`. -/
theorem o25_next127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    2539 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The weights are consistent along kept edges. -/
theorem o25_h4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      o25_bw c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * o25_bw p ≤ o25_bw c := by
  intro p hp c hc hd hl hne
  obtain ⟨-, -, F3, F4, -, -, F7, F8⟩ := facts hP o25_hK E
  have hpp := (hP p hp).1
  rcases o25_bw_special hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd hd
      (F4 3 (by norm_num) (by norm_num) (by simp) (three_dvd_two_pow_add_one hm) p hp)
  · have h13 : 13 ∈ P := F7 13 (by norm_num) (by norm_num) (by simp) (by norm_num)
    obtain rfl : p = 13 :=
      F3 7 (by norm_num) (by norm_num) (by simp) p hp 13 h13 hd (by norm_num)
    norm_num [o25_bw]
  · exact absurd hd (F8 13 (by norm_num) (by norm_num) (by simp) (by norm_num) p hp)
  · rcases o25_next19 hpp hd hl with rfl | h
    · norm_num [o25_bw]
    · exact o25_step_big (T := 151) (by norm_num) h (by norm_num [o25_bw])
  · rcases o25_next37 hpp hd hl with rfl | h
    · norm_num [o25_bw]
    · exact o25_step_big (T := 739) (by norm_num) h (by norm_num [o25_bw])
  · exact o25_step_big (T := 1459) (by norm_num) (o25_next73 hpp hd hl) (by norm_num [o25_bw])
  · rcases o25_next31 hpp hd hl with rfl | h
    · norm_num [o25_bw]
    · exact o25_step_big (T := 619) (by norm_num) h (by norm_num [o25_bw])
  · exact o25_step_big (T := 487) (by norm_num) (o25_next61 hpp hd hl) (by norm_num [o25_bw])
  · exact o25_step_big (T := 2539) (by norm_num) (o25_next127 hpp hd hl) (by norm_num [o25_bw])

/-- The ledger of `5`: the numbers `p + 1`, `p` in a subset of `P`, hold at most two factors
`5` between them. -/
theorem o25_ledger {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    {T : Finset ℕ} (hT : T ⊆ P) : ¬ 5 ^ 3 ∣ ∏ p ∈ T, (p + 1) := by
  intro h
  have h1 : 5 ^ 3 ∣ ∏ p ∈ P, (p + 1) :=
    h.trans (Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hT)
  have h2 : 5 ^ 3 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by
    rw [← E]
    exact Dvd.dvd.mul_left h1 _
  have h3 : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    have e : 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p = 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
    rw [← e]
    exact h2
  have h4 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h4 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
      (Nat.prime_five.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h5p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp h5p
    exact h5 (this ▸ hp)

/-- The leaves with `5 ∣ q + 1` weigh at most `w 19` in total: the root `Q` holds one factor `5`
and is not a leaf, so there is at most one such leaf, it has `q + 1 = 2 ^ k * 5`, and it is `19`
or at least `79`. -/
theorem o25_five_leaves {m : ℕ} {P L : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hLP : L ⊆ P) (hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5)
    {Q : ℕ} (hQP : Q ∈ P) (hQ120 : Q % 120 = 19) (hQ379 : 379 ≤ Q) :
    ∏ q ∈ L.filter (fun q => 5 ∣ q + 1), o25_bw q ≤ 800 / 729 := by
  classical
  have hmem : ∀ q ∈ L.filter (fun q => 5 ∣ q + 1), q ∈ L ∧ 5 ∣ q + 1 :=
    fun q hq => Finset.mem_filter.mp hq
  have hQ5 : 5 ∣ Q + 1 := by omega
  have hQL : Q ∉ L.filter (fun q => 5 ∣ q + 1) := by
    intro hQ
    obtain ⟨hQL, -⟩ := hmem Q hQ
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := Q + 1) (z := 5) (by omega)
      (hleaf Q hQL)
    by_cases hj : 3 ≤ j
    · apply o25_ledger hP h5 E (T := {Q}) (Finset.singleton_subset_iff.mpr hQP)
      rw [Finset.prod_singleton, hkj]
      exact Dvd.dvd.mul_left (pow_dvd_pow 5 hj) _
    · by_cases hk : 3 ≤ k
      · have h8 : 2 ^ 3 ∣ Q + 1 := by
          rw [hkj]
          exact Dvd.dvd.mul_right (pow_dvd_pow 2 hk) _
        norm_num at h8
        omega
      · have hj' : j < 3 := by omega
        have hk' : k < 3 := by omega
        interval_cases j <;> interval_cases k <;> norm_num at hkj <;> omega
  have huniq : ∀ a ∈ L.filter (fun q => 5 ∣ q + 1), ∀ b ∈ L.filter (fun q => 5 ∣ q + 1),
      a = b := by
    intro a ha b hb
    by_contra hab
    obtain ⟨haL, ha5⟩ := hmem a ha
    obtain ⟨hbL, hb5⟩ := hmem b hb
    have haQ : Q ≠ a := fun h => hQL (h ▸ ha)
    have hbQ : Q ≠ b := fun h => hQL (h ▸ hb)
    have hsub : ({Q, a, b} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h
      · rw [h]; exact hQP
      · rw [h]; exact hLP haL
      · rw [h]; exact hLP hbL
    apply o25_ledger hP h5 E hsub
    rw [Finset.prod_insert (by simp [haQ, hbQ]), Finset.prod_pair hab,
      show (5 : ℕ) ^ 3 = 5 * (5 * 5) by norm_num]
    exact mul_dvd_mul hQ5 (mul_dvd_mul ha5 hb5)
  have hval : ∀ q ∈ L.filter (fun q => 5 ∣ q + 1), o25_bw q ≤ 800 / 729 := by
    intro q hq
    obtain ⟨hqL, hq5⟩ := hmem q hq
    have hqQ : Q ≠ q := fun h => hQL (h ▸ hq)
    have hqP := hLP hqL
    have hqp := (hP q hqP).1
    have h25 : ¬ 25 ∣ q + 1 := by
      intro h25
      have hsub : ({Q, q} : Finset ℕ) ⊆ P := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h
        · rw [h]; exact hQP
        · rw [h]; exact hqP
      apply o25_ledger hP h5 E hsub
      rw [Finset.prod_pair hqQ, show (5 : ℕ) ^ 3 = 5 * 25 by norm_num]
      exact mul_dvd_mul hQ5 h25
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 5) (by omega)
      (hleaf q hqL)
    have hj1 : j = 1 := by
      rcases Nat.lt_or_ge j 2 with hj | hj
      · interval_cases j
        · exfalso
          rw [hkj, pow_zero, mul_one] at hq5
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
            (Nat.prime_five.dvd_of_dvd_pow hq5)
          omega
        · rfl
      · exfalso
        apply h25
        rw [hkj, show (25 : ℕ) = 5 ^ 2 by norm_num]
        exact Dvd.dvd.mul_left (pow_dvd_pow 5 hj) _
    subst hj1
    rw [pow_one] at hkj
    by_cases hk : k < 4
    · have hq4 : q = 4 ∨ q = 9 ∨ q = 19 ∨ q = 39 := by
        interval_cases k <;> norm_num at hkj <;> omega
      rcases hq4 with rfl | rfl | rfl | rfl
      · exact absurd hqp (by norm_num)
      · exact absurd hqp (by norm_num)
      · norm_num [o25_bw]
      · exact absurd hqp (by norm_num)
    · have h16 : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h79 : 79 ≤ q := by
        norm_num at h16
        omega
      exact (o25_bw_bounds hqp.two_le).2.trans ((B_anti (by norm_num) h79).trans (by norm_num))
  rcases Finset.eq_empty_or_nonempty (L.filter (fun q => 5 ∣ q + 1)) with h0 | ⟨q, hq⟩
  · rw [h0, Finset.prod_empty]
    norm_num
  · have hs : L.filter (fun q => 5 ∣ q + 1) = {q} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun x hx => huniq x hx q hq⟩
    rw [hs, Finset.prod_singleton]
    exact hval q hq

/-- Step 4 and the conclusion: equation (E) has no solution with `m` odd, `m ≥ 43`, `3 ∤ m`. -/
theorem o25_final {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : m % 2 = 1) (hm43 : 43 ≤ m) (h3 : ¬ 3 ∣ m) : False := by
  classical
  obtain ⟨Q, hQP, -, hQ120, hQ379⟩ := o25_root_ge_379 hP E (Nat.odd_iff.mpr hm) (by omega) h3
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP o25_hK (by norm_num) E o25_bw
    (fun p hp => o25_bw_bounds (hP p hp).1.two_le) (o25_h4 hP E hm)
  have hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ q ∈ L, 0 < o25_bw q := fun q hq =>
    lt_of_lt_of_le (by positivity) (o25_bw_bounds (hP q (hLP hq)).1.two_le).1
  have h5part := o25_five_leaves hP h5 E hLP hleaf hQP hQ120 hQ379
  have hMpart : ∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), o25_bw q ≤
      (o25_bw 3 * o25_bw 7 * o25_bw 31 * o25_bw 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro q hq
      exact (hP q (hLP (Finset.mem_filter.mp hq).1)).1
    · intro q hq
      obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hq5 (hleaf q hqL c hc h2 hd ▸ hd))
    · intro q hq
      have hqL := (Finset.mem_filter.mp hq).1
      exact ⟨hpos q hqL, (o25_bw_bounds (hP q (hLP hqL)).1.two_le).2⟩
    · norm_num [o25_bw]
  have hM0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), o25_bw q :=
    Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le
  have hX : (∏ q ∈ L.filter (fun q => 5 ∣ q + 1), o25_bw q) *
      (∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), o25_bw q) ≤
      (800 / 729) * ((o25_bw 3 * o25_bw 7 * o25_bw 31 * o25_bw 127) * (2048 / 2047)) :=
    mul_le_mul h5part hMpart hM0 (by norm_num)
  rw [Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q + 1) o25_bw] at hX
  have hX0 : (0 : ℚ) ≤ ∏ q ∈ L, o25_bw q := Finset.prod_nonneg fun q hq => (hpos q hq).le
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 43 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm43)
  have hKK : (((1 + 5 ^ 2 : ℕ) : ℚ) / ((5 ^ 2 : ℕ) : ℚ)) = 26 / 25 := by norm_num
  rw [hKK] at hmain
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ q ∈ L, o25_bw q ≤
      (1 + 1 / 2 ^ 43) * (26 / 25) *
        ((800 / 729) * ((o25_bw 3 * o25_bw 7 * o25_bw 31 * o25_bw 127) * (2048 / 2047))) := by
    apply mul_le_mul _ hX hX0 (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    linarith
  have h2 : (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) *
      ((800 / 729) * ((o25_bw 3 * o25_bw 7 * o25_bw 31 * o25_bw 127) * (2048 / 2047))) < 2 := by
    norm_num [o25_bw]
  linarith



namespace OMA.P_Erdos1052_z5_e2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Section 1. The checks, as computable functions on lists of numbers.

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0)

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 2).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 2 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 25 * X.prod ≤ 26 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 2 == 0 then 0 else 1

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 64 + 1) * 26 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 64 * 25 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 26 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  led : ¬ 5 ^ 2 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h13, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 2 ∣ 5 ^ a * s) : 5 ^ 2 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc13 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 2 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 2 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 5 ^ 2 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 25 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 26 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 26 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 25 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 26 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 25 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc13 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 2 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1
    · exact pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Search trees as data, and their checker.

/-- A search tree: `U` and `L` are the two contradictions, `W N' F t` moves the closure to `N'` (with the factors
`F`) and goes on with `t`, `B y t1 t2` splits on whether `y` is a simple prime. -/
inductive T where
  | U : T
  | L : T
  | W : ℕ → List ℕ → T → T
  | B : ℕ → T → T → T

/-- The checker of a tree at the state `X`, `Y`, `N`. -/
def chk : T → List ℕ → List ℕ → ℕ → Bool
  | T.U, X, _, _ => upOk X
  | T.L, X, _, N => lowOk X N
  | T.W N' F t, X, Y, N => winOk X Y F N N' && chk t X Y N'
  | T.B y t1 t2, X, Y, N => decide (y ∉ X) && chk t1 (y :: X) Y N && chk t2 X (y :: Y) N

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (X Y : List ℕ) (N : ℕ), chk t X Y N = true → St P X Y N → False
  | T.U, _, _, _, h, hs => up_kill C hs h
  | T.L, _, _, _, h, hs => low_kill C hs h
  | T.W N' F t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y N' h.2 (extend C hs h.1)
  | T.B y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C t2 X (y :: Y) N h.2 (excl hs hy)

-- Section 7. The search tree (found by an exact search; the kernel runs the checker on it).

-- Shared windows and subtrees of the finite search certificate.
/-- A branch whose outcomes share the remaining certificate. -/
private def T.both (p : ℕ) (next : T) : T := .B p next next

private def window1 : T → T := T.W 131071 [3, 7]

private def window2 : T → T := T.W 524287 [3]

private def window3 : T → T := T.W 1048573 []

private def window4 : T → T := T.W 1994623 [3, 7]

private def window5 : T → T := T.W 2097145 [3, 5, 7]

private def window6 : T → T := T.W 6152191 [3]

private def window7 : T → T := T.W 6152191 [3, 5]

private def window8 : T → T := T.W 7978489 [3, 5, 7]

private def window9 : T → T := T.W 12304381 [3, 5, 7, 47]

private def window10 : T → T := T.W 12304381 [3, 5, 47]

private def window11 : T → T := T.W 33554365 [3, 5, 89, 139]

private def window12 : T → T := T.W 67096573 [3, 5, 31]

private def certificate10 : T :=
  (T.W 49217527 [31, 257] (T.both 49217527 T.L))

private def certificate11 : T :=
  (window7 (T.both 6152191 T.L))

private def certificate12 : T :=
  (T.W 262111 [3, 23] (T.both 262111 T.L))

private def certificate13 : T :=
  (T.W 131071 [3, 7, 97] (T.both 131071 T.L))

private def certificate9 : T :=
  (window11 (T.W 49211527 [3, 5, 31] (T.both 49211527 T.L)))

private def certificate4 : T :=
  (T.W 1310719 [3] (T.B 1310719 (T.W 2621437 [3, 7] T.L) (T.W 2621437 [3, 7, 311] T.L)))

private def certificate5 : T :=
  (T.W 1310719 [3, 13] (T.B 1310719 (T.W 2621437 [3, 5, 7] T.L) (T.W 2621437 [3, 5, 7, 311] T.L)))

private def certificate6 : T :=
  (T.W 20023 [3] (T.both 20023 (T.W 40045 [3, 7] T.L)))

private def certificate7 : T :=
  (T.W 2096893 [] (T.both 2096893 (T.W 4193785 [3, 5, 7, 97] T.L)))

private def certificate8 : T :=
  (window6 (T.B 6152191 (window9 T.L) (T.W 12304381 [3, 5, 7, 47, 647] T.L)))

private def certificate3 : T :=
  (T.W 3989245 [3, 7, 97] (T.W 6152191 [3, 5, 41] (T.both 6152191 (window10 T.L))))

private def certificate1 : T :=
  (T.B 4194271 (window6 (T.B 6152191 (window9 T.L) (T.W 12304381 [3, 5, 7, 47, 541] T.L))) (window6
    (T.B 6152191 (window10 T.L) (T.W 12304381 [3, 5, 47, 541] T.L))))

private def certificate2 : T :=
  (T.B 6152191 (T.W 9621943 [3, 5, 47] (T.both 9621943 (T.W 19243885 [3, 7, 19] T.L))) (T.W 9621943
    [3, 5, 47] (T.both 9621943 (T.W 19243885 [3, 7] T.L))))

set_option maxRecDepth 1000000 in
/-- The search tree: 2227 nodes (1113 splits, 82 upper and 1032 lower contradictions), 2353 windows. -/
def tree : T :=
  (.W 3 [] (.B 3 (.W 5 [] (.W 9 [] (.W 11 [3] (.B 11 (.W 19 [3] (.B 19 (.W 31 [3] (.B 31 .U (.W 37 []
    (.B 37 .U (.W 43 [] (.B 43 .U (.W 85 [3] (.W 127 [3] (.B 127 (.W 151 [] (.B 151 (.W 301 [3, 5,
    11] (.W 601 [3, 7] (.W 1201 [3, 5, 19] (.W 2401 [3, 17, 23] .L)))) (.W 301 [3, 5, 11] (.W 601
    [3, 7] (.W 607 [] (.both 607 (.W 1213 [3, 5, 19] .L))))))) (.W 151 [] (.both 151 (.W 301 [3, 5]
    (.W 601 [3, 7] .L))))))))))))) (.W 31 [3] (.B 31 (.W 43 [3] (.B 43 (.W 61 [] (.B 61 (.W 79 [3]
    (.B 79 .U (.W 127 [5, 11] (.B 127 .U (.W 253 [3] (.W 487 [3, 7, 11] (.B 487 .U (.W 859 [3, 7]
    (.B 859 .U (.W 1279 [3, 23] (.B 1279 .U (.W 1951 [3, 5] (.B 1951 (.W 3901 [3, 19, 23] (.W 5119
    [3, 47] (.B 5119 .U (.W 5503 [] (.B 5503 .U (.W 8191 [3] (.B 8191 .U (.W 13759 [3] (.B 13759 (.W
    15607 [] (.B 15607 .U (.W 31213 [3, 7] (.W 62425 [3, 7] (.W 124849 [3, 13, 149] (.W 131071 [3]
    (.B 131071 (.W 249727 [3] (.B 249727 .U (.W 499453 [3, 11, 19] (window2 (.B 524287 (.W 1048573
    [3, 13, 967] (window3 (.B 1048573 .U (.W 2097145 [3, 7] (.W 3995647 [3, 7] (.B 3995647 (.W
    4194271 [] (.B 4194271 .U (.W 8388541 [3, 5, 929, 2647] (.W 16777081 [3, 47] (.W 16777183 [71]
    (.B 16777183 .U (.W 33554365 [3, 5, 79] (.W 67108351 [3, 31] (.B 67108351 (.W 134216701 [3, 5,
    7, 23] (.W 268433401 [3, 7, 31] (.W 536866801 [3, 5, 7, 13] (.W 536866807 [] (.B 536866807 (.W
    1073733613 [3, 233] (.W 2147467225 [3, 5, 29, 311, 659] .L)) (.W 1073733613 [3, 233] (.W
    2147467225 [3, 5, 311, 659] .L))))))) (.W 134216701 [3, 5, 7, 23] (.W 268433401 [3, 7] (.W
    536866801 [3, 5, 7, 11, 13] .L)))))))))))) (.W 4194271 [] (.B 4194271 (.W 8388541 [3, 5, 929]
    (.W 16777081 [3, 7, 19, 47] (.W 16777183 [3] (.B 16777183 .U (.W 33554167 [3, 79] (.B 33554167
    (.W 67108333 [3, 31, 103, 3109] (.W 134216665 [3, 5, 7, 17] (.W 255721471 [3, 7, 13] (.B
    255721471 (.W 511442941 [3, 5, 7, 13] (.W 511442941 [] (.B 511442941 (.W 1022885881 [3, 233] (.W
    1073733343 [19] (.B 1073733343 (.W 2147466685 [3, 5, 311] (.W 2147483647 [3, 5] (.B 2147483647
    (.W 4294967293 [3, 17, 59] (.W 8589934585 [3, 7, 17, 9241] (.W 17179869169 [3, 5, 7] (.W
    34359738337 [3, 5, 43] (.W 68719476673 [3, 31, 797, 20897, 23039] (.W 137438953345 [3, 7, 17,
    19] .L)))))) (.W 4294967293 [3, 17, 59] (.W 8589934585 [3, 7, 17] (.W 17179869169 [3, 5, 7] (.W
    34359738337 [3, 5, 43] .L))))))) (.W 2147466685 [3, 5, 311] (.W 2147483647 [3] (.B 2147483647
    (.W 4294967293 [3, 5, 17, 59] (.W 8589934585 [3, 7, 9241] (.W 17179869169 [3, 5, 7, 17] .L)))
    (.W 4294967293 [3, 5, 17, 59] (.W 8589934585 [3, 7] .L)))))))) (.W 1022885881 [3, 233] (.W
    1073733343 [3] (.B 1073733343 (.W 2147466685 [3, 5, 13, 311] (.W 2147483647 [3, 5] (.B
    2147483647 (.W 4294967293 [3, 59] (.W 8589934585 [3, 7, 17, 9241] .L)) (.W 4294967293 [3, 59]
    (.W 8589934585 [3, 7, 17] .L))))) (.W 2147466685 [3, 5, 13, 311] (.W 2147483647 [3] (.B
    2147483647 (.W 4294967293 [3, 5, 59] (.W 8589934585 [3, 7, 17, 9241] .L)) (.W 4294967293 [3, 5,
    59] .L)))))))))) (.W 511442941 [3, 5, 7, 13] (.W 1022885881 [3, 233, 659] (.W 1073733343 [7417]
    (.both 1073733343 (.W 2147466685 [3, 5, 307, 311] .L))))))))) (.W 67108333 [3, 31, 103, 3109]
    (.W 134216665 [3, 5, 7] (.W 255721471 [3, 7, 13, 229] (.both 255721471 (.W 511442941 [3, 7, 13]
    .L))))))))))) (.W 8388541 [3, 5, 929] (.W 16777081 [3, 19, 47] (.W 16777183 [71] (.B 16777183
    (.W 33554365 [3, 79] (.W 67108351 [3, 5, 31, 103, 3109] (.both 67108351 .L))) (.W 33554365 [3,
    79] (.W 67108351 [3, 31, 103, 3109] (.both 67108351 .L))))))))))))))) (.W 1048573 [3, 13, 967]
    (.W 2097145 [3, 7] (.W 3995647 [3, 7] (.B 3995647 (.W 4194271 [] (.both 4194271 (.W 8388541 [3,
    929, 2647] .L))) (.W 4194271 [] (.both 4194271 (.W 8388541 [3, 929] .L)))))))))))) (.W 249727
    [3] (.B 249727 (.W 499453 [3, 19] (.W 524287 [19] (.B 524287 (.W 1048573 [3] (window3 (.B
    1048573 (window5 (.W 4194289 [3, 5, 7] .L)) (window5 (.W 4194289 [3, 7] .L))))) (.W 1048573 [3]
    (window5 .L))))) (.W 499453 [3, 19] (window2 (.B 524287 (.W 1048573 [3, 967] (window3 (.both
    1048573 (.W 2097145 [3, 7] .L)))) (.W 1048573 [3, 967] .L))))))))))))) (.W 15607 [] (.B 15607
    (.W 20479 [3] (.B 20479 .U (.W 40957 [3, 5, 7] (.W 81913 [3, 23] (.W 81919 [] (.B 81919 (.W
    131071 [5, 83] (.B 131071 .U (.W 262141 [3, 19] (.W 499423 [3, 5] (.B 499423 (.W 524287 [] (.B
    524287 (.W 655351 [] (.B 655351 (.W 1048573 [3, 5] (.B 1048573 .U (.W 2097145 [3, 7] (.W 4194289
    [3, 7] (.W 5242807 [3, 5] (.B 5242807 (.W 10485613 [3, 5, 47] (.W 10485613 [] (.B 10485613 (.W
    16777183 [3, 5] (.both 16777183 (.W 33554365 [3, 5, 41] .L))) (.W 16777183 [3, 5] (.both
    16777183 (.W 33554365 [3, 41] .L)))))) (.W 10485613 [3, 5, 47] (.W 16777183 [3, 5] (.both
    16777183 .L))))))))) (.W 1048573 [3, 5] (.B 1048573 (.W 2097145 [3, 7] (.W 4194289 [3, 5, 7,
    127] (.W 7045033 [3, 5] (.B 7045033 (.W 14090065 [3, 7, 47] .L) (.W 14090065 [3, 7, 13, 47]
    .L))))) (.W 2097145 [3, 7] (.W 4194289 [3, 7, 127] (.W 7045033 [3, 5] (.both 7045033 .L))))))))
    (.W 655351 [] (.B 655351 (.W 1310701 [3, 5] (.W 2621401 [3, 7] (.W 5242801 [3, 7] .L))) (.W
    1310701 [3, 5] (.W 2621401 [3, 7] .L)))))) (.W 524287 [] (.B 524287 (.W 655351 [] (.B 655351 (.W
    1048573 [3] (.B 1048573 (window5 (.W 4194289 [3, 5, 7] (.W 5242807 [3] (.both 5242807 (.W
    10485613 [5, 7, 47, 59, 71] .L))))) (window5 (.W 4194289 [3, 7] (.W 5242807 [3, 5] (.both
    5242807 .L)))))) (.W 1048573 [3] (.B 1048573 (window5 (.W 4194289 [3, 5, 7, 127] .L)) (window5
    (.W 4194289 [3, 7, 127] .L)))))) (.W 655351 [] (.B 655351 (.W 1310701 [3] (.W 2621401 [5, 7]
    .L)) (.W 1310701 [3] (.W 2621401 [3, 5, 7] .L))))))))))) (.W 131071 [3, 5, 83] (.B 131071 (.W
    262141 [3, 137] (.W 499423 [3, 5, 11, 31] (.B 499423 (window2 (.B 524287 (.W 1048573 [3, 5, 13,
    41] (window3 (.B 1048573 (.W 1310719 [3] (.B 1310719 (.W 2621437 [3, 5, 7] (.W 4194271 [3, 7]
    (.both 4194271 .L))) (.W 2621437 [3, 5, 7, 311] .L))) certificate4))) (.W 1048573 [3, 5, 13, 41]
    certificate4))) (window2 (.B 524287 (.W 1048573 [3, 13, 41] (window3 (.both 1048573
    certificate5))) (.W 1048573 [3, 13, 41] (.W 1310719 [3, 13] (.both 1310719 .L)))))))) (.W 262141
    [3, 137] (.W 499423 [3, 5, 11, 31] (.B 499423 (.W 524287 [] (.both 524287 (.W 1048573 [3, 5, 41]
    .L))) (.W 524287 [] (.both 524287 (.W 1048573 [3, 41] .L)))))))))))))) (.W 20479 [3] (.B 20479
    (.W 40957 [3, 5, 7] (.W 81913 [3, 7, 149] (.W 131071 [3, 83] (.B 131071 (.W 249727 [3, 5, 173]
    (.B 249727 (.W 499453 [3, 5, 11] (.W 524287 [3, 19] (.both 524287 (.W 1048573 [3, 13, 67] .L))))
    (.W 499453 [3, 5, 11] .L))) (.W 249727 [3, 5, 173] (.both 249727 (.W 499453 [3, 5] .L))))))) (.W
    39019 [3, 5, 7] (.B 39019 (.W 78037 [3] (.W 131071 [73, 83] (.both 131071 (.W 262141 [3] .L))))
    (.W 78037 [3, 23, 149] (.W 81919 [3] (.B 81919 (.W 131071 [3, 83] (.both 131071 (.W 249727 [3,
    5, 19] (.both 249727 .L)))) (.W 131071 [3, 83] (.B 131071 (.W 249727 [3, 5, 7, 137] (.both
    249727 .L)) .L)))))))))))))))))))) (.W 3901 [3, 19, 23] (.W 5119 [3, 7] (.B 5119 (.W 5503 [5]
    (.B 5503 (.W 8191 [37] (.B 8191 (.W 16381 [3, 5, 29] (.W 16381 [] (.B 16381 (.W 31231 [3] (.B
    31231 (.W 62461 [7, 31, 181] (.W 124921 [3, 7] (window1 (.B 131071 .U (.W 262141 [3, 5, 7, 13]
    (.W 524281 [3, 19] (.W 524287 [] (.B 524287 (.W 1048573 [3, 17, 43, 97] (window3 (.B 1048573 .U
    (.W 2097145 [3, 233] (.W 2620927 [3, 7] (.B 2620927 (.W 5241853 [3, 5, 7] (.W 10483705 [3, 7,
    19, 47] (.W 16777183 [3, 11, 31] (.B 16777183 (.W 33548287 [3, 5] (.both 33548287 (.W 67096573
    [3, 5, 19, 31] .L))) (.W 33548287 [3, 5] (.both 33548287 .L)))))) (.W 5241853 [3, 5, 7] (.W
    10483705 [3, 7, 47] (.W 16777183 [3, 7, 11, 31] (.both 16777183 (.W 33548287 [3] (.both 33548287
    .L)))))))))))) (.W 1048573 [3, 17, 43, 97] (.W 2097145 [3, 233] (.W 2620927 [7] (.both 2620927
    (.W 5241853 [3, 5, 7] .L))))))))))))) (.W 62461 [7, 31, 181] (.W 124921 [3] (.W 131071 [7, 11]
    (.B 131071 (.W 262141 [3, 5, 7] (.W 499711 [3, 11] (.B 499711 (.W 524287 [3, 19] (.both 524287
    (.W 1048573 [3, 13, 17, 43, 53] .L))) (.W 524287 [3, 19] (.B 524287 (.W 624517 [] (.B 624517 .L
    (.W 1048573 [3, 5, 13, 17, 43] (.both 1048573 .L)))) .L))))) (.W 262141 [3, 5, 7] (.W 499711 [3]
    (.both 499711 .L))))))))) (.W 31231 [3] (.B 31231 (.W 62461 [3, 7, 31] (.W 124921 [3, 7] (.W
    131071 [3] (.B 131071 (.W 262111 [5, 7, 13] (.B 262111 (.W 524221 [3, 11] .L) .L)) (.W 262111
    [5, 7, 13] (.both 262111 .L)))))) (.W 62461 [3, 7, 31] (.W 124921 [3, 7] (.W 131071 [3, 11] (.B
    131071 (.W 262111 [3, 5, 7] (.both 262111 .L)) .L))))))))) (.W 16381 [3, 5, 29] (.W 31231 [3]
    (.both 31231 (.W 62461 [7, 31] .L)))))) (.W 8191 [37] (.B 8191 (.W 16381 [3, 29] (.W 16381 []
    (.B 16381 (.W 20983 [3] (.B 20983 (.W 41965 [7, 31, 181] (.W 83929 [3, 5] .L)) (.W 31231 [5] (.B
    31231 (.W 62461 [3, 7, 31, 181] (.W 124921 [3, 7, 83] .L)) (.W 62461 [3, 7, 31, 181] .L))))) (.W
    20983 [3] (.B 20983 (.W 41965 [3, 7, 31] (.W 83929 [3, 5, 7] .L)) (.W 31231 [5] (.both 31231 (.W
    62461 [3, 7, 31] .L)))))))) (.W 16381 [3, 29] (.W 20983 [3] (.B 20983 (.W 41965 [7, 31] .L) (.W
    31231 [5] (.both 31231 .L))))))))) (.W 5503 [5] (.B 5503 (.W 8191 [37] (.B 8191 (.W 16381 [3, 5]
    (.W 16381 [] (.B 16381 (.W 20479 [3, 131] (.B 20479 (.W 31231 [3] (.B 31231 (.W 62461 [7, 181]
    (.W 124921 [3, 7] .L)) (.W 62461 [7, 181] (.W 124921 [3] .L)))) (.W 31231 [3] (.both 31231 (.W
    62461 [3, 7, 181] .L))))) (.W 20479 [3, 131] (.both 20479 (.W 31231 [3] (.both 31231 (.W 62461
    [3, 7] .L)))))))) (.W 16381 [3, 5] (.W 20479 [3, 131] (.both 20479 (.W 31231 [3] (.both 31231
    .L))))))) (.W 8191 [3, 37] (.B 8191 (.W 13759 [3] (.B 13759 (.W 16381 [3] (.B 16381 (.W 31231
    [3, 7] (.B 31231 (.W 62461 [3, 7, 181] .L) .L)) (.W 31231 [3, 7] (.both 31231 .L)))) (.W 16381
    [3] (.B 16381 (.W 20479 [3, 131] (.B 20479 (.W 20983 [] (.B 20983 (.W 41965 [7, 181] .L) (.W
    31231 [5] (.both 31231 (.W 62461 [3, 7, 181] .L))))) (.W 20983 [] (.B 20983 (.W 41965 [3, 7,
    181] .L) (.W 31231 [3, 5] (.B 31231 (.W 62461 [3, 7, 23, 181] .L) .L)))))) (.W 20479 [3, 131]
    (.B 20479 (.W 20983 [] (.B 20983 (.W 41965 [3, 7] .L) (.W 31231 [5] (.both 31231 .L)))) (.W
    20983 [] (.B 20983 (.W 41965 [3, 7] .L) (.W 31231 [3, 5] (.both 31231 .L)))))))))) (.W 13759 [3]
    (.B 13759 (.W 27517 [3] .L) (.W 20479 [3, 131] (.both 20479 .L)))))))))))))))))))))))) (.W 79
    [3] (.B 79 (.W 127 [3, 5] (.B 127 .U (.W 157 [] (.B 157 .U (.W 313 [3, 13] (.W 625 [3, 7] (.W
    631 [] (.B 631 (.W 991 [3] (.B 991 (.W 1981 [3, 5, 13] (.W 3961 [3, 7, 23] (.W 5503 [3, 7]
    (.both 5503 (.W 7927 [] (.both 7927 .L)))))) (.W 1981 [3, 5, 13] (.W 3961 [3, 5, 23] .L)))) (.W
    991 [3] (.B 991 (.W 1981 [3, 5] (.W 3961 [3, 7, 23] .L)) (.W 1981 [3, 5] (.W 3961 [3, 5, 7, 23]
    .L)))))))))))) (.W 127 [3, 5] (.B 127 (.W 253 [3, 13] (.W 505 [3, 7, 11] (.W 619 [3, 7] (.B 619
    (.W 1237 [3, 5] (.W 1237 [] (.both 1237 (.W 2473 [3, 5, 23] .L)))) (.W 859 [3] (.B 859 (.W 991
    [] (.both 991 (.W 1981 [3, 5, 17] .L))) (.W 991 [] (.B 991 (.W 1279 [3, 5] (.B 1279 (.W 2557 [3,
    5, 7, 23] .L) (.W 2539 [3, 5, 7, 23] (.both 2539 .L)))) (.W 1279 [3, 5] (.B 1279 (.W 2557 [3, 5,
    23] .L) (.W 2539 [3, 5, 23, 37] (.both 2539 .L)))))))))))) (.W 253 [3, 13] (.W 505 [3, 7, 11]
    (.W 619 [7] (.both 619 .L)))))))))) (.W 61 [] (.B 61 (.W 79 [3] (.B 79 (.W 127 [3, 11] (.B 127
    (.W 157 [] (.B 157 .U (.W 313 [3, 5, 11] (.W 487 [3] (.B 487 (.W 631 [3, 7] (.B 631 .U (.W 1261
    [3, 5, 7, 19] (.W 2521 [3, 23] (.W 5041 [3, 5, 7, 17] (.W 8191 [3, 37] (.B 8191 (.W 10111 [] (.B
    10111 (.W 15583 [3, 7] (.B 15583 (.W 16381 [5] (.both 16381 (.W 32761 [3, 5, 7, 73] .L))) (.W
    16381 [5] (.B 16381 (.W 32761 [3, 7, 73] .L) .L)))) (.W 13903 [3, 7] (.B 13903 .L (.W 15583 []
    (.both 15583 .L)))))) (.W 10111 [] (.B 10111 (.W 15583 [3, 7] (.both 15583 .L)) (.W 13903 [3, 7]
    (.both 13903 .L))))))))))) (.W 631 [3, 7] (.B 631 (.W 1261 [3, 5, 19] (.W 1951 [3, 13] (.B 1951
    (.W 3901 [3, 5, 23] (.W 7801 [3, 7, 17, 37, 47] (.W 8191 [3] (.B 8191 (.W 15607 [3, 7] (.B 15607
    (.W 16381 [5] (.B 16381 (.W 27763 [3, 7, 61] (.both 27763 .L)) .L)) .L)) (.W 15607 [3, 7] (.both
    15607 .L)))))) (.W 2683 [3, 23] (.B 2683 (.W 5365 [3, 7, 17] (.W 8191 [3, 5] (.both 8191 (.W
    16381 [3, 5] .L)))) (.W 5365 [3, 5, 7, 17] (.W 8191 [3, 37] (.B 8191 (.W 15493 [3, 5, 7] (.both
    15493 .L)) .L)))))))) (.W 1261 [3, 5, 19] (.W 1951 [3] (.B 1951 (.W 3901 [3, 5, 7, 23] (.W 7801
    [3, 17, 37, 47] .L)) (.W 2683 [3, 7, 23] (.B 2683 (.W 5365 [3, 17] .L) (.W 5365 [3, 5, 17]
    .L))))))))))))) (.W 157 [] (.B 157 (.W 313 [3, 5] (.W 313 [] (.B 313 (.W 487 [3] (.B 487 .U (.W
    973 [5, 7, 19] (.W 1945 [3] (.W 1951 [] (.B 1951 (.W 2503 [23] (.B 2503 (.W 5005 [3, 5, 47] (.W
    8191 [3, 5] (.B 8191 (.W 15607 [3, 7] (.B 15607 (.W 16381 [] (.B 16381 (.W 20023 [3] (.B 20023
    (.W 40045 [3, 7, 181] (.W 80089 [3, 5] .L)) (.W 40045 [3, 7, 181] .L))) certificate6)) (.W 16381
    [] (.B 16381 (.W 20023 [3] (.both 20023 (.W 40045 [3, 7, 181] .L))) certificate6)))) (.W 15607
    [3, 7] (.B 15607 certificate6 (.W 20023 [3] (.both 20023 .L))))))) (.W 5005 [3, 5, 47] (.W 8191
    [3] (.B 8191 (.W 15607 [5, 7, 47] (.B 15607 (.W 16381 [] (.B 16381 (.W 32761 [3, 7] .L) .L))
    .L)) (.W 15607 [5, 7, 47] (.both 15607 .L))))))) (.W 2503 [23] (.B 2503 (.W 2683 [] (.B 2683 (.W
    5365 [3, 5] (.W 8191 [5] (.B 8191 (.W 16381 [3] (.W 16381 [] (.B 16381 (.W 20023 [3] (.B 20023
    (.W 40045 [7, 13, 181] .L) .L)) (.W 20023 [3] (.both 20023 .L))))) (.W 16381 [3] .L)))) (.W 5365
    [3, 5] (.W 8191 [3, 37] (.both 8191 (.W 16381 [3, 5, 7] .L)))))) (.W 2683 [] (.B 2683 (.W 5365
    [3] (.W 8191 [5] (.B 8191 (.W 16381 [3, 5] .L) .L))) (.W 5365 [3, 5] (.W 8191 [3, 37] (.B 8191
    (.W 16381 [3, 5, 7, 47] .L) .L))))))))))))) (.W 487 [3] (.B 487 (.W 973 [3, 7, 19] (.W 1945 [3,
    5, 7] (.W 3889 [3, 5, 23] .L))) (.W 973 [3, 7, 19] (.W 1945 [3, 5] (.W 1951 [] (.B 1951 (.W 3901
    [3, 5, 23] .L) (.W 2683 [3, 23] (.both 2683 .L))))))))))) (.W 313 [3, 5] (.W 487 [3] (.B 487 (.W
    631 [7] (.B 631 (.W 1261 [3, 7, 19] (.W 2521 [3, 13, 23] .L)) (.W 1261 [3, 7, 19] .L))) (.W 631
    [7] (.both 631 (.W 1261 [3, 19] .L)))))))))) (.W 109 [3] (.B 109 (.W 127 [11] (.B 127 (.W 253
    [3, 7] (.W 487 [3, 11] (.B 487 (.W 973 [3, 7, 13] (.W 1945 [3, 5, 7] (.W 3889 [3, 11, 23] .L)))
    (.W 973 [3, 7, 13] (.W 1945 [3, 5] .L))))) (.W 253 [3, 7] (.W 487 [3] (.both 487 (.W 973 [7, 13]
    .L)))))) (.W 127 [11] (.B 127 (.W 253 [3, 5] (.W 439 [3, 11] (.B 439 (.W 487 [] (.B 487 (.W 877
    [3, 7] (.B 877 (.W 1753 [3, 5, 7] .L) .L)) (.W 877 [3, 7] (.both 877 .L)))) (.W 487 [] (.both
    487 (.W 973 [3, 7, 19] .L)))))) (.W 253 [3, 5] (.W 439 [3, 11] (.both 439 .L))))))))) (.W 79 [3]
    (.B 79 (.W 127 [3] (.B 127 (.W 157 [] (.B 157 (.W 313 [3, 5, 11, 13] (.W 313 [] (.B 313 (.W 625
    [3, 7] (.W 991 [3, 5, 19] (.B 991 (.W 1981 [3, 5] .L) (.W 1981 [3, 5, 29] .L)))) (.W 625 [3, 7]
    (.W 991 [3, 19] (.B 991 (.W 1981 [3, 5] .L) .L)))))) (.W 313 [3, 5, 11, 13] (.W 625 [3, 7]
    .L)))) (.W 157 [] (.B 157 (.W 313 [3, 5, 13] (.W 313 [] (.both 313 (.W 625 [3, 7] .L)))) (.W 313
    [3, 5, 13] (.W 625 [3, 7] .L)))))) (.W 109 [3] (.B 109 (.W 127 [3] (.B 127 (.W 253 [7, 13] (.W
    505 [3, 11] .L)) (.W 253 [7, 13] (.W 505 [3] .L)))) (.W 127 [3] (.B 127 (.W 253 [3, 5, 13] (.W
    439 [3, 11] (.both 439 .L))) (.W 253 [3, 5, 13] .L))))))))))) (.W 43 [3] (.B 43 (.W 79 [3] (.B
    79 (.W 127 [5] (.B 127 (.W 157 [] (.B 157 (.W 313 [3, 11] (.W 313 [] (.both 313 (.W 625 [3, 7]
    .L)))) (.W 313 [3, 11] (.W 625 [3, 7] .L)))) (.W 157 [] (.both 157 (.W 313 [3] .L))))) (.W 127
    [5] (.both 127 (.W 253 [3] .L))))) (.W 79 [3] (.B 79 (.W 127 [3] (.B 127 (.W 157 [] (.both 157
    (.W 313 [3, 5, 11] .L))) (.W 157 [] (.both 157 .L)))) (.W 109 [3] (.B 109 .L (.W 127 [] (.B 127
    (.W 253 [3, 5] .L) .L)))))))))))) (.W 19 [3] (.B 19 (.W 23 [] (.B 23 (.W 31 [] (.B 31 (.W 37 []
    (.B 37 (.W 61 [3] (.B 61 .U (.W 73 [3] (.B 73 .U (.W 127 [3, 7] (.B 127 .U (.W 253 [3, 13] (.W
    367 [3, 5] (.B 367 (.W 733 [3, 7] (.W 733 [] (.B 733 (.W 991 [] (.B 991 (.W 1981 [3, 5, 7] (.W
    3961 [3, 7, 23] (.W 7921 [3, 5, 11] (.W 7927 [] (.B 7927 (.W 8191 [] (.both 8191 (.W 16381 [3,
    83] .L))) (.W 8191 [] (.B 8191 (.W 16381 [3] .L) .L))))))) (.W 1981 [3, 5, 7] (.W 2293 [3, 23]
    (.B 2293 (.W 4585 [3] .L) (.W 3967 [3] (.both 3967 (.W 7933 [3, 5, 11] .L)))))))) (.W 991 [] (.B
    991 (.W 1981 [3, 7] (.W 3961 [3, 5, 7, 23] .L)) (.W 1981 [3, 7] (.W 2293 [3, 23] (.B 2293 (.W
    4585 [3, 5] .L) (.W 3967 [3, 5] (.both 3967 .L)))))))))) (.W 733 [3, 7] (.W 991 [3] (.B 991 (.W
    1471 [3, 7] (.both 1471 (.W 2941 [3, 7, 23] .L))) (.W 1471 [3, 7] (.both 1471 (.W 2293 [3, 23]
    (.both 2293 .L)))))))))))))))) (.W 61 [3] (.B 61 (.W 121 [3, 7] (.W 127 [11] (.B 127 (.W 151 []
    (.B 151 (.W 301 [3, 11] (.W 367 [7] (.B 367 .U (.W 487 [] (.B 487 (.W 973 [3, 7] (.W 1471 [3, 5,
    7, 17] (.B 1471 .U (.W 2941 [3, 23] (.W 4831 [3, 5, 17] (.B 4831 (.W 8191 [3, 7] (.B 8191 .U (.W
    9661 [] (.B 9661 .U (.W 15583 [3, 7] (.B 15583 .U (.W 31165 [3, 5, 11] (.W 62329 [3, 5, 7, 11]
    (.W 94207 [3, 5, 7] (.B 94207 (window1 (.B 131071 (.W 154591 [] (.B 154591 (.W 309181 [3, 5, 11,
    23, 29] (.W 524287 [3, 11, 41] (.B 524287 (.W 1048573 [3, 5, 13, 17] (window3 (.B 1048573 (.W
    1236727 [3] (.B 1236727 (.W 2473453 [3, 5, 7, 37] .L) .L)) (.W 1236727 [3] (.both 1236727
    .L))))) (.W 1048573 [3, 5, 13, 17] .L)))) (.W 309181 [3, 5, 11, 23, 29] (.W 524287 [3, 11]
    (.both 524287 (.W 1048573 [3, 5, 13, 17, 29] .L)))))) (.W 154591 [] (.B 154591 (.W 309181 [3, 5,
    23, 29] (.W 524287 [3, 11, 41] (.B 524287 (.W 1048573 [3, 5, 17] .L) .L))) (.W 309181 [3, 5, 23,
    29] (.W 524287 [3, 11] (.both 524287 .L))))))) (window1 (.B 131071 (.W 154591 [] (.B 154591 (.W
    309181 [3, 5, 11, 23, 71] (.W 524287 [3, 7, 11, 41] (.both 524287 (.W 1048573 [3, 5, 7, 13, 17]
    .L)))) (.W 309181 [3, 5, 11, 23, 71] (.W 524287 [3, 7, 11] (.both 524287 .L))))) (.W 154591 []
    (.B 154591 (.W 309181 [3, 5, 23, 71] (.W 524287 [3, 7, 11, 41] (.both 524287 .L))) (.W 309181
    [3, 5, 23, 71] .L))))))))))))))) (.W 8191 [3, 7] (.B 8191 (.W 15583 [3, 7, 29] (.B 15583 (.W
    16381 [5] (.B 16381 (.W 32761 [3, 5, 7, 11] (.W 65521 [3, 5, 7, 181] (.W 94207 [3, 13] (.B 94207
    .U (window1 (.B 131071 .U (.W 262141 [3, 5, 7, 71] (.W 524281 [3, 5, 7, 17, 19] (.W 524287 []
    (.B 524287 .U (.W 889087 [3, 5, 23] (.B 889087 .U (.W 1778173 [3, 5, 7, 17, 19] (.W 1994623 [3]
    (.B 1994623 .U (.W 2991103 [3, 5, 7, 233] (.B 2991103 (.W 5982205 [3, 5, 7, 23] (.W 11964409 [3,
    5, 7, 47] (.W 18824263 [3] (.B 18824263 (.W 23928823 [] (.B 23928823 (.W 33548287 [] (.B
    33548287 (.W 67096573 [5, 31] (.W 134193145 [3, 397] (.W 268386289 [3, 7, 11, 401] (.W 536772577
    [3, 5] (.W 1073545153 [3, 5, 233] (.W 2147090305 [3, 1483] .L)))))) (.W 67096573 [5, 31] (.W
    134193145 [3] (.W 268386289 [7, 11, 401, 1381] (.W 536772577 [3] .L)))))) (.W 33548287 [] (.B
    33548287 (window12 (.W 134193145 [3, 5, 397] (.W 268386289 [3, 7, 11] .L))) (window12 (.W
    134193145 [3, 5] .L)))))) (.W 19788247 [] (.B 19788247 (.W 23928823 [] (.B 23928823 (.W 47857645
    [11, 31, 139] (.W 95715289 [3, 5] (.W 191430577 [3, 5, 7] (.W 382861153 [3, 401] .L)))) (.W
    47857645 [11, 31, 139] (.W 95715289 [3] (.W 191430577 [5, 7] .L))))) (.W 23928823 [11] (.B
    23928823 (.W 33548287 [139] (.B 33548287 (window12 (.W 134193145 [3, 5, 7, 397] (.W 268386289
    [3, 7, 401] .L))) (window12 (.W 79152991 [3, 5] (.B 79152991 (.W 158305981 [3, 5, 7] .L) (.W
    158305981 [3, 5, 7, 1381] .L)))))) (.W 33548287 [139] (.B 33548287 (.W 67096573 [3, 31] (.W
    134193145 [3, 5, 7, 397] .L)) (.W 67096573 [3, 31] (.W 79152991 [3, 5] (.B 79152991 (.W
    158305981 [5, 7] .L) (.W 158305981 [3, 5, 7, 1381] .L)))))))))))))) (.W 5982205 [3, 5, 7, 23,
    31, 97, 113, 1249] (.W 11964409 [3, 5, 7, 47, 59, 103, 157] (.W 18824263 [3, 5, 7, 113] (.B
    18824263 (.W 33548287 [3, 7, 67] (.both 33548287 .L)) (.W 19788247 [3] (.B 19788247 (.W 39576493
    [3, 5, 7, 31, 139] .L) (.W 33548287 [3, 5, 7, 11, 67, 139] (.both 33548287
    .L))))))))))))))))))))))))) (.W 32761 [3, 5, 7, 11] (.W 65521 [3, 5, 7, 181] (.W 94207 [3, 7,
    13] (.B 94207 (window1 (.B 131071 (.W 262111 [3, 5, 29] (.both 262111 (.W 524221 [3, 5, 11, 17]
    .L))) (.W 262111 [3, 5, 29] (.both 262111 (.W 524221 [3, 5, 17] .L))))) (window1 (.B 131071 (.W
    262111 [3, 5, 7, 71] (.both 262111 (.W 524221 [3, 5, 7, 11, 17] .L))) (.W 262111 [3, 5, 7, 71]
    (.both 262111 .L)))))))))) (.W 16381 [5] (.B 16381 (.W 32761 [3, 7, 11] (.W 65521 [3, 5, 7, 11,
    181] (.W 94207 [3, 13] (.B 94207 (window1 (.B 131071 (.W 147073 [] (.B 147073 (.W 294145 [3, 5,
    11, 29] (.W 524287 [3, 5, 19] (.both 524287 .L))) (.W 294145 [3, 5, 11, 23, 29] (.W 524287 [3,
    11, 17, 19] (.both 524287 .L))))) (.W 147073 [] (.B 147073 (.W 294145 [3, 5, 29] .L) (.W 294145
    [3, 5, 23, 29] .L))))) (window1 (.B 131071 (.W 147073 [] (.B 147073 (.W 294145 [3, 5, 11, 71]
    .L) (.W 294145 [3, 5, 7, 11, 23, 71] .L))) (.W 147073 [] (.B 147073 (.W 294145 [3, 5, 71] .L)
    (.W 294145 [3, 5, 7, 23, 71] .L))))))))) (.W 32761 [3, 7, 11] (.W 65521 [3, 5, 7, 11, 181] (.W
    94207 [3, 7, 13] (.B 94207 (window1 (.B 131071 (.W 147073 [] (.B 147073 .L (.W 262111 [3, 5, 23,
    29] (.both 262111 .L)))) .L)) (window1 (.B 131071 (.W 147073 [] (.both 147073 .L)) .L))))))))))
    (.W 15583 [3, 7, 29] (.B 15583 (.W 31165 [3, 5, 7, 11] (.W 62329 [3, 5, 7, 181] (.W 94207 [3, 7,
    13] (.both 94207 .L)))) (.W 31165 [3, 5, 7, 11] (.W 62329 [3, 5, 7, 11, 181] .L)))))))))))) (.W
    973 [3, 7] (.W 1471 [3, 5, 17] (.B 1471 (.W 1951 [] (.B 1951 (.W 3901 [3, 17, 23] (.W 4831 [3,
    17, 47] (.B 4831 (.W 8191 [3] (.B 8191 (.W 9661 [] (.B 9661 (.W 15607 [7] (.B 15607 (.W 16381
    [5] (.both 16381 (.W 32761 [3, 7, 139] .L))) (.W 16381 [5] (.both 16381 (.W 32761 [3, 139]
    .L))))) (.W 15607 [7] (.B 15607 (.W 16381 [5] (.both 16381 (.W 32761 [3, 7] .L))) (.W 16381 [5]
    (.both 16381 (.W 32761 [3] .L))))))) (.W 9661 [] (.B 9661 (.W 15607 [7] (.B 15607 (.W 31213 [3,
    5, 139] .L) .L)) (.W 15607 [7] (.both 15607 .L)))))) (.W 8191 [3] (.both 8191 (.W 15607 [3, 7]
    (.both 15607 .L))))))) (.W 3901 [3, 17, 23] (.W 4831 [3, 17] (.B 4831 (.W 8191 [3, 37] (.B 8191
    (.W 9661 [] (.both 9661 (.W 15493 [7] (.both 15493 .L)))) (.W 9661 [] (.both 9661 .L)))) (.W
    8191 [3, 37] (.B 8191 (.W 15493 [3, 7] (.both 15493 .L)) .L))))))) (.W 1951 [] (.B 1951 (.W 3901
    [3, 23] (.W 4831 [3, 17, 47] (.B 4831 (.W 8191 [3, 7] (.B 8191 (.W 9661 [] (.B 9661 (.W 15607
    [3, 7] (.both 15607 .L)) .L)) .L)) (.W 8191 [3, 7] (.B 8191 (.W 15607 [3, 7, 29] (.both 15607
    .L)) .L))))) (.W 3901 [3, 23] (.W 4831 [3, 17] (.both 4831 (.W 8191 [3, 7, 31, 37] (.both 8191
    .L))))))))))))))) (.W 301 [3, 11] (.W 367 [3] (.B 367 (.W 487 [] (.B 487 (.W 607 [3, 7] (.B 607
    (.W 733 [] (.B 733 (.W 1213 [3, 5, 7] (.B 1213 (.W 2425 [3, 5, 23] (.W 4849 [3, 5, 17] (.W 8191
    [3, 11] (.B 8191 (.W 15583 [3, 31] (.B 15583 (.W 16381 [5] (.B 16381 (.W 32761 [3, 5] (.W 65521
    [3, 5, 7, 181] (.W 131041 [3, 7, 17] (.W 131071 [7] (.B 131071 (.W 262141 [3, 5, 19, 139] (.W
    308101 [3, 11] (.both 308101 (.W 524287 [3, 5, 19] (.both 524287 .L))))) (.W 262141 [3, 5, 19,
    139] (.W 308101 [3] (.both 308101 .L)))))))) (.W 32761 [3, 5] (.W 65521 [3, 5, 7] (.W 131041 [3,
    7, 17] .L))))) (.W 16381 [5] (.B 16381 (.W 32761 [3, 5] (.W 65521 [3, 5, 7, 181] (.W 131041 [3,
    7, 17] .L))) (.W 32761 [3, 5] (.W 65521 [3, 5, 7] (.W 131041 [3, 7, 17] .L))))))) (.W 15583 [3,
    31] (.both 15583 (.W 31165 [3, 5] (.W 62329 [3, 5, 7] .L)))))))) (.W 2425 [3, 5, 23] (.W 4849
    [3, 5, 17] (.W 8191 [3, 5, 11] (.both 8191 (.W 15583 [3] (.both 15583 .L)))))))) (.W 1213 [3, 5,
    7] (.B 1213 (.W 2425 [3, 23] (.W 4849 [3, 5, 17] (.W 8191 [3] (.B 8191 (.W 11743 [31] (.both
    11743 .L)) .L)))) (.W 2425 [3, 23] (.W 4849 [3, 5, 17] .L)))))) (.W 733 [] (.B 733 (.W 1465 [3,
    5, 7] (.W 2929 [3, 5, 11, 23] (.W 5857 [3, 5, 17] .L))) (.W 1465 [3, 5, 7] (.W 2929 [3, 11, 23]
    .L)))))) (.W 607 [3, 7] (.B 607 (.W 733 [] (.B 733 (.W 1213 [3, 5] (.B 1213 (.W 1951 [5] (.B
    1951 (.W 3901 [3, 5, 23] (.W 7801 [3, 11, 17, 47] .L)) (.W 3901 [3, 5, 23] (.W 7801 [3, 11, 17]
    .L)))) (.W 1951 [5] (.B 1951 (.W 3901 [3, 23] (.W 7801 [3, 5, 11, 17, 47] .L)) (.W 3901 [3, 23]
    .L))))) (.W 1213 [3, 5] (.both 1213 (.W 1951 [3] (.both 1951 (.W 3901 [3, 5, 23] .L))))))) (.W
    733 [] (.B 733 (.W 1465 [3, 5] (.W 1951 [5] (.B 1951 (.W 3901 [3, 11, 23] .L) (.W 3901 [3, 7,
    11, 23] .L)))) (.W 1465 [3, 5] (.W 1951 [3] (.B 1951 (.W 3901 [3, 5, 11, 23] .L) .L))))))))) (.W
    487 [] (.B 487 (.W 607 [3, 7] (.B 607 (.W 1213 [3, 5, 7] (.W 1213 [] (.B 1213 (.W 1471 [] (.B
    1471 (.W 2941 [3, 5, 23] (.W 5881 [3, 5, 17] .L)) (.W 2941 [3, 5, 23] .L))) (.W 1471 [] (.both
    1471 (.W 2941 [3, 23] .L)))))) (.W 1213 [3, 5, 7] (.W 1471 [3] (.B 1471 (.W 2941 [3, 11, 23] .L)
    (.W 1747 [] (.B 1747 .L (.W 3493 [3, 11, 23] .L)))))))) (.W 607 [3, 7] (.B 607 (.W 1213 [3, 5]
    (.W 1213 [] (.B 1213 (.W 1471 [] (.B 1471 (.W 1951 [] (.both 1951 (.W 3901 [3, 5, 17, 23] .L)))
    (.W 1951 [] (.B 1951 (.W 3901 [3, 5, 23] .L) .L)))) (.W 1471 [] (.B 1471 (.W 1951 [] (.B 1951
    (.W 3901 [3, 17, 23] .L) .L)) (.W 1951 [] (.both 1951 .L))))))) (.W 1213 [3, 5] (.W 1471 [3]
    (.both 1471 .L)))))))))))) (.W 151 [] (.B 151 (.W 301 [3] (.W 367 [7] (.B 367 (.W 487 [] (.B 487
    (.W 733 [3, 7] (.B 733 (.W 1465 [3, 7, 17] (.W 2929 [3, 5, 23] .L)) (.W 1465 [3, 7, 17] (.W 2929
    [3, 23] .L)))) (.W 733 [3, 7] (.B 733 (.W 1465 [3, 17] (.W 1951 [5] (.both 1951 .L))) (.W 1465
    [3, 17] .L))))) (.W 487 [] (.B 487 (.W 973 [3, 7] (.W 1471 [3, 7, 17] (.both 1471 .L))) (.W 973
    [3, 7] (.W 1471 [3, 17] (.both 1471 .L)))))))) (.W 301 [3] (.W 367 [3] (.B 367 (.W 487 [] (.B
    487 (.W 607 [7] (.B 607 (.W 733 [] (.B 733 (.W 1213 [3, 7] (.B 1213 (.W 2425 [3, 5, 23] .L) .L))
    (.W 1213 [3, 7] (.both 1213 .L)))) (.W 733 [] (.both 733 (.W 1465 [3, 7] .L))))) (.W 607 [7] (.B
    607 (.W 733 [] (.both 733 (.W 1213 [3] (.both 1213 .L)))) (.W 733 [] (.B 733 (.W 1465 [3] .L)
    .L)))))) (.W 487 [] (.B 487 (.W 607 [7] (.both 607 (.W 1213 [3, 7] .L))) (.W 607 [7] (.B 607 (.W
    1213 [3] .L) .L)))))))))))) (.W 121 [3, 7] (.W 127 [3] (.B 127 (.W 151 [] (.B 151 (.W 301 [3,
    11, 13] (.W 367 [7] (.B 367 (.W 733 [3, 7] (.W 733 [] (.both 733 (.W 991 [] (.both 991 .L)))))
    (.W 733 [3, 7] .L)))) (.W 301 [3, 11, 13] (.W 367 [3] (.both 367 (.W 607 [3, 7] (.both 607
    .L))))))) (.W 151 [] (.B 151 (.W 301 [3, 13] (.W 367 [7] (.both 367 (.W 733 [3, 7] .L)))) (.W
    301 [3, 13] (.W 367 [3] (.both 367 .L)))))))))))) (.W 37 [] (.B 37 (.W 73 [3] (.W 73 [] (.B 73
    (.W 127 [7] (.B 127 (.W 253 [3, 5] (.W 367 [3, 11] (.both 367 (.W 733 [3, 7, 11] .L)))) (.W 253
    [3, 5] (.W 367 [3] (.B 367 (.W 733 [7, 11] .L) .L))))) (.W 127 [7] (.B 127 (.W 253 [3] (.W 367
    [3, 5, 11] (.both 367 .L))) (.W 253 [3] .L)))))) (.W 73 [3] (.W 127 [3, 7] (.B 127 (.W 151 []
    (.both 151 (.W 301 [3, 11] .L))) .L))))))) (.W 31 [] (.B 31 (.W 37 [] (.B 37 (.W 47 [] (.B 47
    (.W 61 [] (.B 61 (.W 73 [3] (.B 73 .U (.W 127 [3, 11] (.B 127 (.W 253 [3, 11] (.W 487 [3, 5, 11]
    (.B 487 (.W 751 [3, 7] (.B 751 (.W 1501 [3, 5, 7] (.W 3001 [3, 19, 23] (.W 6001 [3, 5, 17] (.W
    6007 [] (.B 6007 (.W 8191 [3] (.B 8191 (.W 9397 [] (.B 9397 .U (.W 15583 [3, 41] (.B 15583 (.W
    16381 [5] (.B 16381 .U (.W 32761 [3, 5, 19] (.W 37591 [3, 7] (.B 37591 .U (.W 75181 [3, 5, 7]
    (.W 131071 [3, 5, 7] (.B 131071 .U (.W 262111 [3, 5, 7, 19] (.B 262111 .U (.W 444517 [3, 47] (.B
    444517 (.W 524287 [3, 5] (.B 524287 .U (.W 1048447 [3, 17, 673] (.B 1048447 .U (.W 1994623 [3]
    (.B 1994623 (.W 3989245 [3, 5, 7, 71] (window8 (.W 15956977 [3, 5, 47, 241] (.W 31913953 [3, 7,
    113, 1531] (.W 63827905 [3, 5, 31, 887] .L))))) (.W 3989245 [3, 5, 7, 71, 1249] (window8 (.W
    15956977 [3, 5, 7, 47, 241] .L))))))))) (.W 524287 [3, 5] (.B 524287 (.W 1048447 [3, 5, 11, 13,
    17] (.B 1048447 (window3 (.B 1048573 .U (.W 1778071 [3, 5, 11] (.B 1778071 .U (.W 1994623 [] (.B
    1994623 .U (.W 2096893 [3] (.B 2096893 .U (.W 4193785 [3, 5, 7, 11, 1249] (.W 8387569 [3, 5, 7,
    43] (.W 16775137 [3, 5, 7, 47, 113] (.W 16777183 [3] (.B 16777183 (.W 24412447 [3, 5, 7] (.B
    24412447 (.W 48824893 [3, 5, 29, 31, 139] (.W 77585077 [3, 13, 317] (.B 77585077 (.W 155170153
    [3, 5, 7, 19] (.W 310340305 [3, 5, 61] .L)) (.W 155170153 [3, 5, 7, 19, 61] (.W 310340305 [3, 5,
    13] .L))))) (.W 48824893 [3, 5, 29, 31, 59, 139, 211] (.W 49209343 [3] (.B 49209343 (.W 77585077
    [3, 5, 31, 317] (.B 77585077 (.W 155170153 [3, 5, 7, 19] (.W 310340305 [3, 7, 61, 137] .L)) (.W
    153976831 [3, 5, 7, 17, 19, 61] (.B 153976831 (.W 307953661 [3] .L) (.W 307953661 [3, 7, 13, 41,
    137] .L))))) (.W 77585077 [3, 5, 31, 317] (.B 77585077 (.W 97649791 [] (.B 97649791 (.W
    195299581 [5, 7, 19, 61] .L) (.W 195299581 [3, 5, 7, 19, 61, 12437] .L))) (.W 97649791 [61] (.B
    97649791 (.W 195299581 [3, 5, 7, 19] .L) (.W 153976831 [3, 5, 7, 17, 19, 41] (.B 153976831 .L
    (.W 307953661 [3, 5, 7, 13, 41, 137, 1759, 12437] .L)))))))))))) (.W 24412447 [3, 5, 7] (.B
    24412447 (.W 48824893 [3, 29, 31, 73, 139] (.W 77585077 [3, 5, 13, 317] (.B 77585077 (.W
    155170153 [3, 5, 7] .L) (.W 155170153 [3, 5, 7, 61] .L)))) (.W 48824893 [3, 29, 31, 59, 73, 139,
    211] (.W 49209343 [3] (.B 49209343 (.W 77585077 [3, 5, 31, 317] (.B 77585077 (.W 155170153 [3,
    5, 7, 109] .L) (.W 153976831 [3, 5, 7, 17, 61, 109] (.both 153976831 .L)))) (.W 77585077 [3, 5,
    31, 317] (.B 77585077 (.W 97649791 [] (.both 97649791 .L)) (.W 97649791 [3, 61] (.B 97649791 .L
    (.W 153976831 [3, 5, 7, 17, 41, 109] (.both 153976831 .L)))))))))))))))))))))))) (window3 (.B
    1048573 (.W 1778071 [3, 5, 11] (.B 1778071 .U (.W 1994623 [] (.B 1994623 .U (.W 3989245 [3, 5,
    7, 11, 71, 1249] (.W 7978489 [3, 5, 7, 43] (.W 15956977 [3, 5, 7, 47] (.W 24412447 [3, 5, 7,
    113, 1531] (.B 24412447 (.W 48824893 [3, 5, 31, 139] (.W 97649785 [3, 11, 13, 29, 61, 317] (.W
    155170303 [3, 5, 7, 13] (.both 155170303 .L)))) (.W 48824893 [3, 5, 31, 59, 139, 211, 887] (.W
    49209343 [3] (.B 49209343 (.W 98418685 [3, 5, 11, 29, 31, 41, 61, 317] (.W 153976831 [3, 5, 7,
    13, 17] (.both 153976831 .L))) (.W 97649791 [3, 5, 11, 29, 31, 41, 61, 317] (.B 97649791 .L (.W
    153976831 [3, 5, 7, 13, 17, 23, 41] (.both 153976831 .L)))))))))))))))) (.W 1778071 [3, 5, 11]
    (.B 1778071 (.W 1994623 [] (.B 1994623 (.W 3989245 [3, 7, 53, 71] (window8 (.W 15956977 [3, 5,
    7, 47] (.W 16777183 [3, 7, 113, 1531] (.B 16777183 .U (.W 33554365 [3, 887] (.W 56898271 [3, 31]
    (.B 56898271 (.W 113796541 [3, 5, 11] (.W 227593081 [3, 5, 7, 47, 109] (.W 255311743 [3] (.B
    255311743 (.W 510623485 [3, 7, 457] .L) (.W 510623485 [3, 7, 83, 457] .L))))) (.W 113796541 [3,
    5, 11] (.W 227593081 [3, 5, 7, 109] (.W 227593087 [] (.B 227593087 (.W 255311743 [] (.B
    255311743 (.W 510623485 [3, 7, 13] .L) (.W 510623485 [3, 7, 13, 83] .L))) (.W 255311743 [] (.B
    255311743 (.W 510623485 [3, 7, 997] .L) (.W 510623485 [3, 7, 83, 997] .L))))))))))))))) (.W
    3989245 [3, 7, 53, 71, 1249] (window8 (.W 15956977 [3, 5, 7, 47] (.W 16777183 [3, 113, 1531]
    (.both 16777183 (.W 33554365 [3, 139, 887] .L)))))))) (.W 1994623 [] (.B 1994623 (.W 3989245 [3,
    5, 7, 11, 71] (window8 (.W 15956977 [3, 5, 7, 47] (.W 16777183 [3, 7, 113, 1531] (.B 16777183
    (.W 24412447 [3, 5] (.B 24412447 (.W 48824893 [3, 5, 31] .L) (.W 48824893 [3, 5, 31, 59, 211,
    887] .L))) (.W 24412447 [3, 5] (.B 24412447 (.W 48824893 [3, 5, 31, 73] .L) (.W 48824893 [3, 5,
    31, 59, 73, 211, 887] .L)))))))) (.W 3989245 [3, 5, 7, 11, 71, 1249] (.W 7978489 [3, 5, 7, 43]
    (.W 15956977 [3, 5, 7, 47] .L))))))))))) (.W 1048447 [3, 5, 11, 13, 17] (.B 1048447 (.W 1778071
    [3, 5, 11] (.B 1778071 (.W 1994623 [] (.B 1994623 (.W 2096893 [3] (.B 2096893 (.W 4193785 [5, 7,
    53] (.W 8387569 [3, 5] (.W 16775137 [3, 7, 47, 113] (.W 33550273 [3, 7] .L)))) (.W 4193785 [5,
    7, 53] (.W 8387569 [3] (.W 16775137 [5, 7, 47, 113] .L))))) (.W 2096893 [3] (.B 2096893 (.W
    4193785 [3, 5, 7, 53, 1249] (.W 8387569 [3, 5] (.W 16775137 [3, 7, 47, 113] .L))) (.W 4193785
    [3, 5, 7, 53, 1249] (.W 8387569 [3, 5] .L)))))) (.W 1994623 [] (.B 1994623 (.W 2096893 [3] (.B
    2096893 (.W 4193785 [3, 5, 7, 11] (.W 8387569 [3, 5, 7] (.W 16775137 [3, 5, 7, 47, 113] .L)))
    (.W 4193785 [3, 5, 7, 11] (.W 8387569 [3, 7] (.W 16775137 [3, 5, 7, 47, 113] .L))))) (.W 2096893
    [3] (.B 2096893 (.W 4193785 [3, 5, 7, 11, 1249] (.W 8387569 [3, 5, 7, 43] (.W 16775137 [3, 5, 7,
    47, 113] .L))) (.W 4193785 [3, 5, 7, 11, 1249] (.W 8387569 [3, 5, 7, 43] .L)))))))) (.W 1778071
    [3, 5, 11] (.B 1778071 (.W 1994623 [] (.B 1994623 (.W 3989245 [3, 7, 53, 71] (window8 .L)) (.W
    3989245 [3, 7, 53, 71, 1249] (window8 .L)))) (.W 1994623 [] (.B 1994623 (.W 3989245 [3, 5, 7,
    11, 71] (window8 .L)) (.W 3989245 [3, 5, 7, 11, 71, 1249] (.W 7978489 [3, 5, 7, 43]
    .L)))))))))))))))))))))) (.W 16381 [5] (.B 16381 (.W 32761 [3, 19] (.W 36037 [7, 181] (.B 36037
    .U (.W 37591 [] (.B 37591 .U (.W 75181 [3, 5, 7] (.W 131071 [3, 5, 7] (.B 131071 .U (.W 262141
    [3, 5, 7, 19, 23] (.W 444517 [3, 47] (.B 444517 (.W 524287 [3, 11, 19] (.B 524287 (.W 1048573
    [3, 5, 17, 673] (window3 (.B 1048573 (.W 2097145 [3, 37, 233] (.W 4194289 [3, 5, 7, 113] (.W
    8388577 [3, 7] (.W 16777153 [3, 5, 7, 47, 113, 241] .L)))) (.W 2097145 [3, 37, 233] (.W 4194289
    [3, 5, 7, 113] (.W 8388577 [3, 5, 7] .L)))))) (.W 1048573 [3, 5, 17, 673] (.W 2097145 [3, 37,
    233] (.W 4194289 [3, 5, 7, 113] .L))))) (.W 524287 [3, 11, 19] (.B 524287 (.W 1048573 [3, 5, 13,
    17, 29] (window3 (.B 1048573 (.W 1778071 [3, 5, 11, 31] (.B 1778071 (.W 3556141 [3, 5, 7, 37,
    233] (.W 7112281 [3, 5, 7, 53, 113] .L)) (.W 3556141 [3, 5, 7, 11, 31, 37, 233] (.W 7112281 [3,
    5, 7, 113] .L)))) (.W 1778071 [3, 5, 11, 31] (.B 1778071 (.W 3556141 [3, 7, 37, 233] (.W 7112281
    [3, 5, 7, 53, 113] .L)) (.W 3556141 [3, 7, 11, 31, 37, 233] (.W 7112281 [3, 5, 7, 113] .L)))))))
    (.W 1048573 [3, 5, 13, 17, 29] (.W 1778071 [3, 5, 11, 31] (.B 1778071 (.W 3556141 [3, 7, 37,
    233] .L) (.W 3556141 [3, 7, 11, 31, 37, 233] .L))))))))))))))))) (.W 32761 [3, 19] (.W 36037 [3,
    7] (.B 36037 (.W 72073 [3, 5, 7] (.W 72073 [] (.B 72073 (.W 131071 [3] (.B 131071 (.W 262111 [5,
    19] (.B 262111 (.W 524221 [3, 11] (.W 524221 [] (.B 524221 (window2 (.B 524287 (.W 1048573 [5,
    7, 13, 17] (window3 (.both 1048573 (.W 2097145 [3, 11] .L)))) (.W 1048573 [5, 7, 13, 17] (.W
    2097145 [3, 11] .L)))) (window2 (.B 524287 (.W 1048573 [3, 5, 7, 13, 17] (window3 (.both 1048573
    (.W 2097145 [3, 11, 13] .L)))) (.W 1048573 [3, 5, 7, 13, 17] .L)))))) (.W 524221 [3, 11]
    (window2 (.B 524287 (.W 1048447 [5, 7, 17] (.B 1048447 (.W 1048573 [13] (.both 1048573 (.W
    2096893 [3, 11] (.both 2096893 .L)))) .L)) (.W 1048447 [5, 7, 17] (.both 1048447 .L))))))) (.W
    262111 [5, 19] (.B 262111 (.W 524221 [3] (.W 524221 [] (.B 524221 (.W 524287 [] (.both 524287
    (.W 1048573 [5, 7, 17] .L))) (.W 524287 [] (.both 524287 (.W 1048573 [3, 5, 7, 17] .L)))))) (.W
    524221 [3] .L))))) (.W 131071 [3] (.B 131071 (.W 262111 [3, 5, 19] (.both 262111 (.W 524221 [3,
    5, 11] .L))) (.W 262111 [3, 5, 19] (.both 262111 (.W 524221 [3, 5] .L)))))))) (.W 37591 [] (.B
    37591 (.W 75181 [3, 5, 7] (.W 75181 [] (.B 75181 (.W 131071 [3] (.B 131071 (.W 262111 [19, 23,
    53] (.B 262111 (.W 524221 [3, 11] (.W 524221 [] (.B 524221 (window2 (.B 524287 (.W 1048573 [5,
    7, 13, 17] (window3 (.both 1048573 (.W 2097145 [3] .L)))) (.W 1048573 [5, 7, 13, 17] .L)))
    (window2 (.B 524287 (.W 1048573 [3, 5, 7, 13] (window3 (.both 1048573 (.W 2097145 [3, 13] .L))))
    (.W 1048573 [3, 5, 7, 13] .L)))))) (.W 524221 [3, 11] (window2 (.both 524287 (.W 1048447 [5, 7]
    (.both 1048447 .L))))))) (.W 262111 [19, 23, 53] (.both 262111 (.W 524221 [3] .L))))) (.W 131071
    [3] (.B 131071 (.W 262111 [3, 19, 23] (.both 262111 (.W 524221 [3, 7, 11] .L))) (.W 262111 [3,
    19, 23] (.both 262111 (.W 524221 [3, 7] .L)))))))) (.W 75181 [3, 5, 7] (.W 131071 [3, 5, 7] (.B
    131071 (.W 262111 [3, 5, 7, 19, 23] (.both 262111 (.W 444517 [3, 11, 47] (.both 444517 .L))))
    (.W 262111 [3, 5, 7, 19, 23] (.both 262111 .L)))))))))))))))) (.W 9397 [] (.B 9397 (.W 15583
    [41] (.B 15583 (.W 18793 [3] (.B 18793 .U (.W 37585 [3, 5, 7] (.W 75169 [3, 5] (.W 131071 [3, 5,
    7] (.B 131071 (.W 262141 [3, 19] (.W 524281 [3, 5, 11, 13] (window2 (.B 524287 (.W 1048573 [3,
    5, 13] (window3 (.both 1048573 (.W 1994623 [3, 5] (.both 1994623 .L))))) (.W 1048573 [3, 5, 13]
    (.W 1994623 [3, 5] (.both 1994623 .L))))))) (.W 262141 [3, 19] (.W 524281 [3, 5, 13] (.W 524287
    [] (.both 524287 (.W 1048573 [3, 5] .L))))))))))) (.W 18793 [3] (.B 18793 (.W 37585 [3, 7] (.W
    75169 [3, 5] (.W 131071 [3] (.B 131071 (.W 150343 [] (.B 150343 (.W 300685 [3, 11, 19, 23] (.W
    524287 [3, 5] (.both 524287 (.W 1048573 [3, 5, 13] .L)))) (.W 300685 [3, 11, 19, 23] (window2
    (.both 524287 (.W 1048573 [5, 13] .L)))))) (.W 150343 [] (.B 150343 (.W 300685 [3, 19, 23] (.W
    524287 [3, 5] (.B 524287 (.W 1048573 [3, 5] .L) .L))) (.W 300685 [3, 19, 23] (window2 (.both
    524287 .L))))))))) (.W 37585 [3, 7] (.W 75169 [3, 5] (.W 131071 [3, 5] (.B 131071 (.W 262141 [3,
    19, 23] .L) .L)))))))) (.W 15583 [3, 41] (.B 15583 (.W 31165 [3, 5, 19] (.W 37591 [3, 5, 7] (.B
    37591 (.W 75181 [3, 5] (.W 75181 [] (.B 75181 (window1 (.B 131071 (.W 262141 [3, 19, 53] .L)
    .L)) (window1 (.B 131071 (.W 262141 [3, 19] .L) .L))))) (.W 75181 [3, 5, 7] (.W 131071 [3, 5, 7]
    (.both 131071 .L)))))) (.W 31165 [3, 5, 19] (.W 36037 [3, 7] (.B 36037 (.W 72073 [3, 5, 7] .L)
    (.W 37591 [] (.B 37591 (.W 75181 [3, 5] .L) (.W 75181 [3, 5, 7] .L)))))))))))) (.W 8191 [3] (.B
    8191 (.W 9397 [] (.B 9397 (.W 15583 [3] (.B 15583 (.W 16381 [] (.B 16381 (.W 18793 [3] (.B 18793
    .U (.W 37585 [5, 7, 181] (.W 75169 [3] (.W 131071 [5, 7, 97] (.B 131071 .U (.W 262141 [3] (.W
    524281 [3, 5, 13, 19, 29] (.W 524287 [] (.B 524287 (.W 1048573 [3] (window3 (.B 1048573 .U (.W
    1994623 [3, 5, 7] (.B 1994623 .U (.W 3989245 [3, 7, 233] (.W 4811263 [3, 5] (.B 4811263 .U (.W
    6152191 [] (.B 6152191 .U (window9 (.W 16777183 [3, 1307] (.B 16777183 (.W 33548287 [3, 5, 11,
    89, 139] (.B 33548287 (window12 (.W 134193145 [3, 5, 7, 31, 79, 397] (.W 268386289 [3, 7, 19,
    569] (.W 536772577 [3, 5, 7, 19, 313] .L)))) (window12 (.W 134193145 [3, 5, 7, 31, 79, 2731] (.W
    268386289 [3, 7, 19, 569, 1381] .L))))) (.W 33548287 [3, 5, 11, 89, 139] (.B 33548287 (window12
    (.W 134193145 [3, 5, 7, 31, 79, 397] (.W 268386289 [3, 7, 569] .L))) (window12 (.W 134193145 [3,
    5, 7, 31, 79, 2731] .L))))))))))))))))) (.W 1048573 [3] (.W 1994623 [3, 5, 7] (.B 1994623 (.W
    3989245 [3, 7, 233] (.W 4811263 [3, 5] (.B 4811263 (.W 6152191 [] (.both 6152191 (window9 .L)))
    (.W 6152191 [] (.both 6152191 (.W 12304381 [3, 7, 47] .L)))))) (.W 3989245 [3, 7, 233] (.W
    4811263 [3] (.B 4811263 (.W 6152191 [] (.both 6152191 (.W 12304381 [5, 7, 47] .L))) (.W 6152191
    [] (.B 6152191 (window9 .L) .L)))))))))))))))))) (.W 18793 [3] (.B 18793 (.W 37585 [3, 5, 7] (.W
    75169 [3, 5, 7] (.W 131071 [3, 7, 97] (.B 131071 (.W 150343 [] (.B 150343 .U (.W 262111 [3] (.B
    262111 .U (.W 524221 [3, 5, 11, 29] (window2 (.B 524287 (.W 1048447 [3, 5] (.B 1048447 .U (.W
    1048573 [13] (.B 1048573 .U (window4 (.B 1994623 .U (.W 3989245 [3, 7, 97] (.W 4194271 [3, 7]
    (.B 4194271 (window7 (.B 6152191 .U (.W 12304381 [3, 5, 7, 47, 541] (.W 16777183 [3, 1531] (.B
    16777183 (.W 33554167 [3, 5, 89, 139] (.B 33554167 .U (.W 49211527 [3, 5, 31, 257] (.B 49211527
    (.W 98423053 [3] (.W 196846105 [5, 7, 19, 73, 229] (.W 393692209 [3] (.W 787384417 [5, 7, 13,
    233, 16699] (.W 1574768833 [3] (.W 2147483647 [5, 17, 31, 61] (.B 2147483647 (.W 4294967293 [3,
    5, 47] (.W 8589934585 [3, 5, 43, 89, 9241] .L)) (.W 4294967293 [3, 5, 47] .L)))))))) (.W
    98423053 [3, 11, 79] (.W 196846105 [3, 5, 7, 19, 181, 229] (.W 393692209 [3, 5, 7] (.W 787384417
    [3, 5, 7, 13, 19, 233, 16699] .L)))))))) (.W 33554167 [3, 5, 89, 139] (.B 33554167 (.W 49211527
    [3, 31, 257] (.B 49211527 (.W 98423053 [3, 5, 17] (.W 196846105 [3, 5, 7, 73] (.W 393692209 [3,
    5, 7] (.W 787384417 [3, 5, 7, 13, 233, 16699] .L)))) (.W 98423053 [3, 5, 11, 17, 79] (.W
    196846105 [3, 5, 7, 181] (.W 393692209 [3, 5, 7] .L))))) (.W 49211527 [3, 31, 257] (.B 49211527
    (.W 98423053 [3, 5] (.W 196846105 [3, 5, 7, 73, 229] (.W 393692209 [3, 7] .L))) (.W 98423053 [3,
    5, 11, 79] (.W 196846105 [3, 5, 7, 181, 229] .L))))))))))) (window7 (.B 6152191 (window10 (.W
    16777183 [3, 19, 71, 1531] (.B 16777183 (.W 33554365 [3, 139] (.W 49217527 [5, 31, 257] (.B
    49217527 (.W 67108351 [3, 11] (.B 67108351 (.W 98435053 [3] (.both 98435053 (.W 196870105 [3, 5,
    7, 19, 31] (.W 393740209 [3, 5, 7] .L)))) (.W 98435053 [3] (.both 98435053 (.W 196870105 [3, 5,
    7, 19] (.W 393740209 [3, 5, 7, 11] .L)))))) (.W 67108351 [3, 11] (.B 67108351 (.W 134216701 [3,
    5] (.W 196870111 [5, 7, 19, 31] (.B 196870111 (.W 393740221 [3, 5, 7] .L) .L))) (.W 134216701
    [3, 5] (.W 196870111 [3, 5, 7, 19] (.both 196870111 .L)))))))) (.W 33554365 [3, 139] (.W
    49217527 [3, 31, 257] (.B 49217527 (.W 67108351 [3, 11] (.B 67108351 (.W 98435053 [3, 5] (.both
    98435053 (.W 196870105 [3, 5, 7, 31] .L))) (.W 98435053 [3, 5] (.both 98435053 (.W 196870105 [3,
    5, 7] .L))))) (.W 67108351 [3, 11] (.both 67108351 (.W 134216701 [3, 5] .L))))))))) (.W 12304381
    [3, 5, 47, 541] (.W 16777183 [3, 71, 1531] (.B 16777183 (window11 (.W 49211527 [3, 5, 31, 257]
    (.B 49211527 (.W 67108351 [3] (.both 67108351 .L)) (.W 67108351 [3, 11] (.both 67108351 .L)))))
    (window11 (.W 49211527 [3, 31, 257] (.B 49211527 .L (.W 67108351 [3, 11] (.both 67108351
    .L))))))))))))))))))) (.W 1048447 [3, 5] (.B 1048447 (.W 1994623 [3, 7, 13] (.B 1994623 (.W
    2096893 [] (.B 2096893 (.W 4193785 [3, 5, 7, 97] (.W 4194271 [5] (.B 4194271 (window6 (.B
    6152191 .U (window9 (.W 24608761 [3, 7] (.W 33554167 [3, 5, 89] (.B 33554167 (.W 67108333 [3, 5,
    31, 257] (.W 134216665 [3, 7, 17, 181] (.W 255311743 [3, 5, 7] (.B 255311743 (.W 510623485 [3,
    5, 13, 19] (.W 1021246969 [3, 5, 233, 16699] .L)) (.W 510623485 [3, 5, 13, 19] .L))))) (.W
    67108333 [3, 5, 31, 257] (.W 134216665 [3, 7, 181] (.W 255311743 [3, 5, 7, 229] (.B 255311743
    (.W 510623485 [3, 5, 13, 19] .L) .L)))))))))) (window6 (.B 6152191 (window10 (.W 24608761 [3, 7,
    19, 71] (.W 49217521 [3, 31, 257] (.W 49217527 [] (.B 49217527 (.W 67108351 [5] (.B 67108351 (.W
    98435053 [3] (.both 98435053 (.W 196870105 [3, 5, 7, 31] .L))) (.W 98435053 [3] (.both 98435053
    (.W 196870105 [3, 5, 7] .L))))) (.W 67108351 [5] (.both 67108351 (.W 134216701 [3] .L))))))))
    (window10 (.W 24608761 [3, 7, 71] (.W 49217521 [3, 5, 31, 89, 257] .L)))))))) (.W 4193785 [3, 5,
    7, 97] (.W 4194271 [3] (.B 4194271 (window6 (.B 6152191 (window9 (.W 24608761 [3, 7, 19] (.W
    33554167 [3, 29] (.both 33554167 certificate10)))) (window9 (.W 24608761 [3, 7] (.W 33554167 [3,
    5, 29, 89] (.both 33554167 .L)))))) (window6 (.B 6152191 (window10 (.W 24608761 [3, 7, 19, 71]
    .L)) (window10 (.W 24608761 [3, 7, 71] .L))))))))) (.W 2096893 [] (.B 2096893 (.W 4193785 [3, 7,
    97] (.W 4194271 [5] (.B 4194271 (window6 (.B 6152191 (window9 (.W 24608761 [3, 7, 19] (.W
    33554167 [3, 139] (.both 33554167 certificate10)))) (window9 (.W 24608761 [3, 5, 7] (.W 33554167
    [3, 5, 89, 139] (.both 33554167 .L)))))) (window6 (.B 6152191 (window10 (.W 24608761 [3, 7, 19,
    71] .L)) (window10 (.W 24608761 [3, 5, 7, 71] .L))))))) (.W 4193785 [3, 7, 97] (.W 4194271 [3]
    (.B 4194271 (window6 (.B 6152191 (.W 12304381 [5, 7, 47] (.W 24608761 [3, 19] .L)) (.W 12304381
    [5, 7, 47] (.W 24608761 [3, 5] .L)))) (window6 (.B 6152191 (window10 (.W 24608761 [3, 19, 71]
    .L)) (window10 .L)))))))))) (.W 1994623 [3, 7, 13] (.B 1994623 (.W 3989245 [3, 7, 97] (.W
    4194271 [5, 7] certificate1)) (.W 3989245 [3, 7, 97] (.W 4194271 [3, 7]
    certificate1))))))))))))) (.W 150343 [] (.B 150343 (.W 262111 [3] (.B 262111 .U (.W 524221 [3,
    5, 29] (window2 (.B 524287 (.W 1048447 [3] (.B 1048447 (window3 (.B 1048573 .U (.W 1202743 [3]
    (.B 1202743 .U (.W 1994623 [7] (.B 1994623 .U (.W 2096893 [] (.B 2096893 .U (.W 4193785 [3, 7]
    (window7 (.B 6152191 (window10 (.W 16777183 [3, 19] (.B 16777183 (.W 33554365 [3, 7, 29, 139]
    (.W 49217527 [3, 5, 31] (.B 49217527 (.W 98435053 [3, 5] (.W 98435053 [] (.both 98435053 (.W
    196870105 [3, 5, 7, 19] .L)))) (.W 98435053 [3, 5] (.W 196870105 [3, 5, 7, 19] .L))))) (.W
    33554365 [3, 7, 29, 139] (.W 49217527 [3, 31] (.both 49217527 (.W 98435053 [3, 5] .L)))))))
    (window10 (.W 16777183 [3] (.B 16777183 (.W 33554365 [3, 5, 7, 29, 89, 139] (.W 67108729 [3, 5,
    31] .L)) (.W 33554365 [3, 5, 7, 29, 89, 139] (.W 67108729 [3, 31] .L)))))))))))))))) (window3
    (.B 1048573 (.W 1202743 [3] (.B 1202743 .U (.W 1994623 [7] (.B 1994623 .U (.W 3989245 [3, 5, 7]
    (.W 6152191 [3, 5, 7] (.B 6152191 (window9 (.W 24608761 [3, 7, 19, 1531] (.W 49217521 [3, 5, 31,
    139] (.W 49217527 [] (.both 49217527 (.W 98435053 [3, 5, 11] .L)))))) (.W 12304381 [3, 5, 7, 47,
    541] (.W 24608761 [3, 5, 7, 1531] (.W 49211527 [3, 5, 31, 89, 139] (.both 49211527 .L)))))))))))
    (.W 1202743 [3] (.B 1202743 (.W 1994623 [7] (.B 1994623 .U (.W 3989245 [3, 5, 7] (.W 6152191 [3,
    5, 7] (.B 6152191 (.W 9621943 [3, 5, 47] (.B 9621943 (.W 16777183 [3, 19, 1531] (.B 16777183 (.W
    33554365 [3, 5, 139] (.W 49217527 [3, 5, 31] (.B 49217527 (.W 98435053 [3, 11, 211] (.W 98435053
    [] (.both 98435053 (.W 196870105 [3, 5, 7, 19] .L)))) (.W 98435053 [3, 11, 211] .L)))) (.W
    33554365 [3, 5, 139] (.W 49217527 [3, 31] (.both 49217527 (.W 98435053 [3, 5, 11, 211] .L))))))
    (.W 16777183 [3, 19, 1531] (.B 16777183 (.W 33554365 [3, 139] (.W 49217527 [5, 31] (.both
    49217527 (.W 98435053 [3, 11] .L)))) (.W 33554365 [3, 139] (.W 49217527 [3, 5, 31] (.both
    49217527 .L))))))) (.W 9621943 [3, 5, 47] (.B 9621943 (.W 16777183 [3, 541, 1531] (.B 16777183
    certificate9 (window11 (.W 49211527 [3, 31] (.both 49211527 .L))))) (.W 16777183 [3, 541, 1531]
    (.B 16777183 certificate9 (window11 .L)))))))))) (.W 1994623 [7] (.B 1994623 (.W 3989245 [3, 7]
    (.W 6152191 [3, 5, 7] (.B 6152191 (.W 12304381 [3, 47] (.W 16777183 [7, 19, 1531] (.both
    16777183 (.W 33554365 [3, 7] .L)))) (.W 12304381 [3, 47, 541] (.W 16777183 [3, 7, 1531] (.both
    16777183 (.W 33554365 [3, 7, 89] .L))))))) (.W 3989245 [3, 7] (.W 6152191 [3, 5, 7] (.B 6152191
    (window10 (.W 16777183 [3, 19, 1531] (.both 16777183 .L))) (.W 12304381 [3, 5, 47, 541]
    .L)))))))))))) (.W 1048447 [3] (.B 1048447 (.W 1202743 [3] (.B 1202743 (.W 1994623 [7] (.B
    1994623 (.W 2096893 [] (.B 2096893 (.W 4193785 [3, 5, 7] (window7 (.B 6152191 (.W 9621943 [3,
    47] (.B 9621943 (.W 19243885 [3, 7, 19] (.W 38487769 [3, 5, 31] (.W 49217527 [3] (.both 49217527
    (.W 98435053 [3, 5, 211] .L))))) (.W 19243885 [3, 7, 19] (.W 38487769 [3, 31] (.W 49217527 [5]
    (.both 49217527 .L)))))) (.W 9621943 [3, 47] (.B 9621943 (.W 19243885 [3, 7] (.W 38487769 [3, 5,
    31, 89] .L)) (.W 19243885 [3, 7] (.W 38487769 [3, 31, 89] .L))))))) (.W 4193785 [3, 5, 7]
    (window6 certificate2)))) (.W 2096893 [] (.B 2096893 (.W 4193785 [3, 5, 7] (window7
    certificate2)) (.W 4193785 [3, 5, 7] (window6 (.B 6152191 (.W 9621943 [5, 47] (.B 9621943 (.W
    19243885 [3, 19] .L) .L)) (.W 9621943 [5, 47] (.both 9621943 .L))))))))) (.W 1994623 [7] (.B
    1994623 (.W 2096893 [] (.B 2096893 (.W 4193785 [3, 5, 7] (window7 (.both 6152191 (.W 12304381
    [3, 47] .L)))) (.W 4193785 [3, 5, 7] (window7 (.both 6152191 (window10 .L)))))) (.W 2096893 []
    (.B 2096893 (.W 4193785 [3, 7] (window7 (.both 6152191 (window10 .L)))) (.W 4193785 [3, 7]
    certificate11))))))) (.W 1202743 [3] (.B 1202743 (.W 1994623 [7] (.B 1994623 (.W 3989245 [3, 5,
    7] (.W 6152191 [3, 5, 7] (.both 6152191 (.W 9621943 [3, 47] (.both 9621943 .L))))) (.W 3989245
    [3, 5, 7] (.W 6152191 [3, 7] (.both 6152191 .L))))) (.W 1994623 [7] (.B 1994623 (.W 3989245 [3,
    7] (.W 6152191 [3, 5, 7] (.both 6152191 .L))) (.W 3989245 [3, 7] .L)))))))))))) (.W 262111 [3]
    (.B 262111 (.W 524221 [3, 5, 29] (.W 524221 [] (.B 524221 (.W 524287 [] (.B 524287 (.W 1048573
    [3, 5, 17] (window3 (.B 1048573 (window4 (.B 1994623 (.W 3989245 [3, 5, 7, 97] (.W 6152191 [3,
    5, 41] (.B 6152191 (window9 (.W 24608761 [3, 7, 19, 1447] .L)) (window9 (.W 24608761 [3, 7,
    1447] .L))))) (.W 3989245 [3, 5, 7, 97] (.W 6152191 [3, 41] (.B 6152191 (window9 (.W 24608761
    [3, 19, 1447] .L)) (window9 .L)))))) (window4 (.both 1994623 certificate3))))) (.W 1048573 [3,
    5, 17] (window4 (.both 1994623 (.W 3989245 [3, 7, 97] .L)))))) (.W 524287 [] (.B 524287 (.W
    1048573 [3, 5] (window3 (.B 1048573 (window4 (.B 1994623 (.W 3989245 [3, 5, 7, 13, 97]
    certificate11) (.W 3989245 [3, 5, 7, 13, 97] (window6 (.both 6152191 .L))))) (window4 (.both
    1994623 (.W 3989245 [3, 7, 13, 97] .L)))))) (.W 1048573 [3, 5] (window4 (.B 1994623 (.W 3989245
    [3, 7, 13, 97] .L) .L)))))))) (.W 524221 [3, 5, 29] (window2 (.B 524287 (.W 1048447 [3, 5] (.B
    1048447 (window3 (.B 1048573 (window4 (.both 1994623 certificate7)) (window4 (.B 1994623
    certificate7 (.W 2096893 [] (.B 2096893 (.W 4193785 [3, 7, 97] .L) .L)))))) (window3 (.B 1048573
    (window4 (.both 1994623 (.W 3989245 [3, 5, 7, 97] .L))) (window4 (.both 1994623 .L)))))) (.W
    1048447 [3, 5] (.both 1048447 (window4 (.both 1994623 .L))))))))))))))) (.W 37585 [3, 5, 7] (.W
    75169 [3, 7] (.W 131071 [3, 5, 7, 97] (.B 131071 (.W 262111 [3] (.B 262111 (.W 524221 [3, 5, 11,
    13, 29] .L) .L)) (.W 262111 [3] (.both 262111 .L)))))))))) (.W 16381 [] (.B 16381 (.W 18793 [3]
    (.B 18793 (.W 37585 [3, 7, 181] (.W 75169 [3, 5] (.W 131071 [3, 7, 97] (.B 131071 (.W 150343 []
    (.B 150343 .U (.W 300685 [3, 11, 23] (.W 524287 [3, 19, 29] (.B 524287 (.W 1048573 [3, 5, 13,
    43] (window3 (.B 1048573 (.W 2097145 [3, 7, 233] (.W 4194271 [3, 5, 7, 97] (.both 4194271
    certificate8))) (.W 2097145 [3, 7, 233] (.W 4194271 [3, 5, 7, 97] (.both 4194271
    certificate11)))))) (.W 1048573 [3, 5, 13, 43] (.W 2097145 [3, 7, 233] (.W 4194271 [3, 5, 7, 97]
    (.both 4194271 .L))))))))) (.W 150343 [] (.B 150343 (.W 300685 [3, 23] (.W 524287 [3, 5, 19, 29]
    (.B 524287 (.W 1048573 [3, 5, 43] (window3 (.B 1048573 (.W 1202743 [3] (.B 1202743 (.W 2405485
    [3, 5, 7, 233] (.W 4810969 [3, 5, 7] (window6 (.both 6152191 .L)))) (.W 2405485 [3, 5, 7, 233]
    (.W 4810969 [3, 5, 7] .L)))) (.W 1202743 [3] (.both 1202743 (.W 2405485 [3, 7, 233] (.W 4810969
    [3, 5, 7] .L))))))) (.W 1048573 [3, 5, 43] (.W 1202743 [3] (.both 1202743 (.W 2405485 [3, 7,
    233] .L))))))) (.W 300685 [3, 23] (.W 524287 [3, 19, 29] (.B 524287 (.W 1048573 [3, 5, 43]
    (window3 (.both 1048573 (.W 2097145 [3, 7, 233] .L)))) (.W 1048573 [3, 5, 43] .L)))))))))) (.W
    37585 [3, 7, 181] (.W 75169 [3, 5] (.W 131071 [3, 5, 7, 97] (.both 131071 (.W 262141 [3, 23]
    .L))))))) (.W 18793 [3] (.B 18793 (.W 37585 [3, 7] (.W 75169 [3, 5, 7] (.W 131071 [3, 97] (.both
    131071 (.W 150343 [] (.both 150343 certificate12)))))) (.W 37585 [3, 7] (.W 75169 [3, 5, 7] (.W
    131071 [3, 5, 97] (.both 131071 .L)))))))))) (.W 15583 [3] (.B 15583 (.W 16381 [5] (.B 16381 (.W
    32761 [3, 5, 7, 19] (.W 37591 [7, 181] (.B 37591 (.W 75181 [3] (.W 75181 [] (.B 75181 (.W 131071
    [7, 97] (.both 131071 (.W 262141 [3, 53] .L))) (.W 131071 [7, 97] (.both 131071 (.W 262141 [3]
    .L)))))) (.W 75181 [3, 7] (.W 131071 [3, 5, 7, 97] (.B 131071 (.W 190753 [3, 7] (.both 190753
    .L)) .L)))))) (.W 32761 [3, 5, 7, 19] (.W 37591 [3, 7] (.B 37591 (.W 75181 [3, 7] (.W 75181 []
    (.both 75181 certificate13))) (.W 75181 [3, 7] (.W 131071 [3, 5, 7, 97] (.both 131071 .L))))))))
    (.W 16381 [5] (.B 16381 (.W 32761 [3, 7, 19] (.W 36037 [7, 181] (.B 36037 (.W 72073 [3, 7] (.W
    72073 [] (.both 72073 certificate13))) (.W 37591 [] (.B 37591 (.W 75181 [3, 5] (.W 75181 []
    (.both 75181 certificate13))) (.W 75181 [3, 5, 7] (.W 131071 [3, 5, 7, 97] (.both 131071
    .L)))))))) (.W 32761 [3, 7, 19] (.W 36037 [3, 7] (.B 36037 (.W 72073 [3, 7] .L) (.W 37591 []
    (.both 37591 (.W 75181 [3, 5, 7] .L)))))))))))) (.W 9397 [] (.B 9397 (.W 15583 [3] (.B 15583 (.W
    18793 [3] (.B 18793 (.W 37585 [5, 7] (.W 75169 [3, 5] certificate13)) (.W 37585 [5, 7] (.W 75169
    [3] .L)))) (.W 18793 [3] (.both 18793 (.W 37585 [3, 7] (.W 75169 [3, 5] .L)))))) (.W 15583 [3]
    (.B 15583 (.W 31165 [3, 5, 7, 19] (.W 37591 [3, 5, 7] (.B 37591 (.W 75181 [3] .L) (.W 75181 [3,
    7] .L)))) (.W 31165 [3, 5, 7, 19] (.W 36037 [3, 7] (.both 36037 .L)))))))))))))) (.W 1501 [3, 5,
    7] (.W 3001 [3, 23] (.W 6001 [3, 5, 17, 31] (.W 8191 [3, 5] (.B 8191 (.W 9397 [] (.both 9397
    .L)) .L))))))) (.W 751 [3, 7] (.B 751 (.W 1501 [3, 5, 7] (.W 1951 [19] (.B 1951 (.W 3901 [3, 23]
    (.W 6007 [3, 5, 17, 47] (.B 6007 (.W 8191 [3] (.B 8191 (.W 9397 [] (.both 9397 .L)) .L)) (.W
    8191 [3] (.both 8191 .L))))) (.W 3901 [3, 23] (.W 4513 [3, 17] (.B 4513 (.W 6007 [] (.both 6007
    .L)) (.W 6007 [5] (.both 6007 .L)))))))) (.W 1501 [3, 5, 7] (.W 1951 [3] (.both 1951 (.W 3901
    [3, 23, 31] .L))))))))) (.W 253 [3, 11] (.W 487 [3, 5] (.both 487 (.W 751 [3, 7] (.both 751 (.W
    1501 [3, 7] .L)))))))))) (.W 73 [3] (.B 73 (.W 127 [3] (.B 127 (.W 253 [5, 11, 13] (.W 505 [3,
    11] (.W 751 [3, 7, 11] (.B 751 (.W 991 [] (.B 991 (.W 1981 [3, 5, 19] (.W 3961 [3, 5, 7, 23]
    .L)) (.W 1981 [3, 5, 19] (.W 3961 [3, 5, 23] .L)))) (.W 991 [] (.B 991 (.W 1981 [3, 5] (.W 3961
    [3, 5, 7, 23, 31] .L)) (.W 1981 [3, 5] .L))))))) (.W 253 [5, 11, 13] (.W 505 [3] (.W 751 [7, 11]
    (.B 751 (.W 991 [] (.both 991 .L)) .L)))))) (.W 127 [3] (.B 127 (.W 253 [3, 11, 13] (.W 505 [3,
    5, 11] (.W 751 [3, 7] (.both 751 .L)))) (.W 253 [3, 11, 13] (.W 505 [3, 5] .L)))))))) (.W 61 []
    (.B 61 (.W 73 [3] (.B 73 (.W 127 [5, 11] (.B 127 (.W 191 [5] (.B 191 (.W 381 [3, 11] (.W 487 [3]
    (.B 487 (.W 973 [3, 7, 11] (.W 1945 [3, 5, 7] (.W 3889 [3, 5, 23] .L))) (.W 973 [3, 7, 11] (.W
    1945 [3, 5] (.W 1951 [] (.both 1951 (.W 3901 [3, 5, 23] .L)))))))) (.W 381 [3, 5, 11] (.W 383 []
    (.B 383 (.W 487 [] (.B 487 (.W 973 [3, 7, 11] (.W 1531 [3, 5, 7] (.both 1531 (.W 3061 [3, 5, 23]
    .L)))) (.W 973 [3, 7, 11] (.W 1531 [3, 5] (.both 1531 .L))))) (.W 487 [19] (.B 487 (.W 761 [3,
    7, 11] (.B 761 (.W 1521 [3, 7] .L) (.W 1521 [3, 5, 7, 13] .L))) (.W 761 [3, 7, 11, 17] (.B 761
    (.W 1521 [3] .L) (.W 1521 [3, 5, 7, 13] .L)))))))))) (.W 191 [5] (.B 191 (.W 381 [3] (.W 487 [3]
    (.both 487 (.W 973 [7, 11] .L)))) (.W 381 [3, 5] (.W 383 [] (.B 383 (.W 487 [] (.both 487 (.W
    973 [3, 7, 11] .L))) (.W 487 [19] (.B 487 (.W 973 [5, 7, 11, 13] .L) (.W 973 [5, 7, 11, 13, 17]
    .L)))))))))) (.W 127 [5, 11] (.B 127 (.W 191 [3] (.B 191 (.W 381 [3, 5, 11] (.W 487 [3] (.both
    487 (.W 973 [3, 7] .L)))) (.W 381 [3, 5, 11, 13] (.W 383 [] (.B 383 (.W 487 [] (.both 487 (.W
    973 [3, 7] .L))) (.W 443 [] (.B 443 (.W 487 [] (.B 487 (.W 973 [3, 7] .L) .L)) (.W 487 [] (.B
    487 (.W 761 [3, 7] (.both 761 .L)) .L))))))))) (.W 191 [3] (.B 191 (.W 381 [3, 5] .L) (.W 381
    [3, 5, 13] .L))))))) (.W 73 [3] (.B 73 (.W 127 [3, 5] (.B 127 (.W 191 [5] (.B 191 (.W 381 [3,
    11, 13] (.W 761 [3, 7, 11] .L)) (.W 381 [3, 7, 11, 13] (.W 383 [] (.B 383 (.W 765 [3, 7, 11] .L)
    (.W 743 [3, 7, 11, 19] (.both 743 .L))))))) (.W 191 [5] (.B 191 (.W 381 [3, 13] .L) (.W 381 [3,
    7, 13] .L))))) (.W 127 [3, 5] (.B 127 (.W 191 [3, 5] (.B 191 (.W 381 [3, 5, 11, 13] .L) (.W 381
    [3, 5, 7, 11, 13] .L))) (.W 191 [3, 5] (.B 191 (.W 381 [3, 5, 13] .L) (.W 381 [3, 5, 7, 13]
    .L))))))))))) (.W 47 [] (.B 47 (.W 61 [] (.B 61 (.W 121 [3] (.W 127 [11] (.B 127 (.W 151 [] (.B
    151 (.W 301 [3, 11] (.W 487 [3, 7] (.both 487 (.W 751 [3, 7] (.both 751 .L))))) (.W 301 [3, 11]
    (.W 487 [3] (.both 487 .L))))) (.W 151 [] (.B 151 (.W 301 [3, 11] (.W 487 [3, 7] (.both 487
    .L))) (.W 301 [3, 11] .L)))))) (.W 121 [3] (.W 127 [3] (.both 127 (.W 151 [] (.both 151 (.W 301
    [3, 11, 13] .L)))))))) (.W 61 [] (.B 61 (.W 113 [3, 5] (.B 113 (.W 127 [11] (.both 127 (.W 253
    [3] .L))) (.W 127 [11] (.B 127 (.W 151 [] (.B 151 (.W 191 [] (.B 191 (.W 381 [3, 7, 11] .L) (.W
    381 [3, 5, 7, 11] .L))) (.W 191 [] (.B 191 (.W 381 [3, 11] .L) (.W 227 [] (.B 227 .L (.W 383 [3,
    5, 11] (.both 383 .L)))))))) (.W 151 [] (.B 151 (.W 191 [] (.B 191 (.W 381 [3, 7] .L) .L)) (.W
    191 [] (.both 191 .L)))))))) (.W 113 [3, 5] (.B 113 (.W 127 [3] (.B 127 (.W 253 [3, 13] .L) .L))
    (.W 127 [3] (.B 127 (.W 151 [] (.B 151 (.W 191 [5] (.both 191 (.W 381 [3, 7, 11, 13] .L))) (.W
    191 [5] (.B 191 (.W 381 [3, 11, 13] .L) .L)))) (.W 151 [] (.both 151 .L)))))))))))) (.W 37 []
    (.B 37 (.W 47 [] (.B 47 (.W 73 [3] (.B 73 (.W 127 [3] (.B 127 (.W 253 [5, 11] (.W 505 [3, 11]
    .L)) (.W 253 [5, 11] .L))) (.W 127 [3] (.both 127 (.W 253 [3, 11] .L))))) (.W 73 [3] (.B 73 (.W
    127 [5] (.B 127 (.W 191 [5] (.both 191 .L)) .L)) (.W 127 [5] (.B 127 (.W 191 [3] (.both 191 .L))
    .L)))))) (.W 47 [] (.B 47 (.W 93 [3] (.W 127 [3] (.B 127 (.W 151 [] (.both 151 .L)) .L))) (.W 93
    [3] .L))))))))) (.W 23 [] (.B 23 (.W 31 [] (.B 31 (.W 61 [3] (.W 61 [] (.B 61 (.W 79 [3] (.B 79
    (.W 127 [7, 11] (.B 127 (.W 157 [] (.both 157 (.W 313 [3, 11] .L))) (.W 157 [] (.both 157 (.W
    313 [3] .L))))) (.W 127 [7, 11] (.both 127 (.W 229 [3] (.both 229 .L)))))) (.W 79 [3] (.B 79 (.W
    127 [3, 7] (.B 127 (.W 157 [] (.both 157 (.W 313 [3, 11, 13] .L))) (.W 157 [] (.both 157 .L))))
    (.W 127 [3, 7] (.B 127 (.W 229 [3] (.both 229 .L)) .L))))))) (.W 61 [3] (.W 79 [3] (.both 79
    .L))))) (.W 29 [] (.B 29 (.W 31 [] (.B 31 (.W 61 [3] (.W 61 [] (.both 61 (.W 121 [3, 5] .L))))
    (.W 61 [3] .L))) (.W 31 [] (.B 31 (.W 47 [3] (.B 47 (.W 61 [] (.B 61 (.W 79 [3] (.B 79 (.W 127
    [3, 11] (.B 127 (.W 157 [] (.both 157 (.W 313 [3, 11] .L))) (.W 157 [] (.both 157 .L)))) (.W 127
    [3, 11] (.B 127 (.W 253 [3, 11] .L) .L)))) (.W 79 [3] (.B 79 (.W 127 [3] (.B 127 (.W 157 []
    (.both 157 .L)) .L)) (.W 127 [3] (.both 127 .L)))))) (.W 59 [] (.B 59 (.W 61 [] (.both 61 (.W
    121 [3] .L))) (.W 61 [] (.B 61 (.W 79 [3] (.B 79 (.W 127 [5, 11] (.B 127 (.W 157 [] (.both 157
    .L)) .L)) (.W 127 [5, 7, 11] (.both 127 .L)))) (.W 79 [3] (.B 79 (.W 127 [3, 5] (.both 127 .L))
    (.W 127 [3, 5, 7] (.both 127 .L)))))))))) (.W 47 [3] (.B 47 (.W 79 [3] (.both 79 .L)) (.W 59 []
    (.both 59 .L)))))))))))))))) (.W 5 [] (.W 9 [] (.W 17 [3] .L)))))

-- Section 8. The step.

theorem step_proof {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 2) (ha4 : padicValNat 2 n % 4 = 2) :
    padicValNat 2 n ≤ 63 := by
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5P : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 5)
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) = P at hP E h5P
  generalize padicValNat 2 n = m at E ha4 hm
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, -, S3, -, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 5) (e := 2) (by norm_num)) E
  have h5m : 5 ∣ 2 ^ m + 1 := five_dvd_two_pow_add_one ha4
  have h13d : 13 ∣ 1 + 5 ^ 2 := by norm_num
  have h13P := S7 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) h13d
  have h7P := S1 7 (by norm_num) (by norm_num) (hn5 (by norm_num)) 13 h13P (by norm_num)
  have hled : ¬ 5 ^ 2 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 5 * 5 ^ 2 ∣ (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) := by
      have e : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) =
          (2 ^ m + 1) * (∏ p ∈ P, (p + 1)) * (1 + 5 ^ 2) := by ring
      rw [e]
      exact (Nat.mul_dvd_mul h5m hd).mul_right _
    rw [E] at h1
    have h2 : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by ring
      rw [e, mul_comm (5 ^ 2) 5]
      exact h1
    have h3 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h5P (h5 ▸ hp)
  have e1 : (1 + 5 ^ 2 : ℕ) = 26 := by norm_num
  have e2 : (5 ^ 2 : ℕ) = 25 := by norm_num
  have C : Ctx P m :=
    { hP := hP
      E := by
        rw [e1, e2] at E
        exact E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hc13 := S8 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) h13d
      led := hled
      hm := hm }
  refine sound C tree [7, 13] [5] 3 (by decide +kernel) ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> assumption
  · rw [List.mem_singleton.mp hy]
    exact h5P
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.P_Erdos1052_z5_e2


-- The path weights and local successor cases below adapt the merged 5^2 odd-exponent proof by @aroth01.
namespace OMA.FiveSquareFourDivides
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- H1 isolates the five-divisible leaves. Such a leaf has q+1 = 2^i 5^j;
-- all of them together consume at most two factors of 5.
def H1 : Prop :=
  ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ 5 ∣ q + 1 ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5)) →
    (¬ 5 ^ 3 ∣ ∏ q ∈ L, (q + 1)) → ¬ (19 ∈ L ∧ 79 ∈ L) →
    (∏ q ∈ L, (if q = 19 then (800 / 729 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤
      (800 / 729) * (500 / 498)

theorem prime_large {m q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : 2 ^ 19 ∣ m) (hd : q ∣ 2 ^ m + 1) : 1000000 ≤ q := by
  obtain ⟨k, rfl⟩ := hm
  have hz : (((2 ^ (2 ^ 19 * k) + 1 : ℕ) : ZMod q)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hd
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
  rw [Nat.mul_comm (2 ^ 19) k, pow_mul] at hz
  let x := (2 : ZMod q) ^ k
  have hx : x ^ (2 ^ 19 : ℕ) = -1 := by
    change ((2 : ZMod q) ^ k) ^ (2 ^ 19 : ℕ) = -1
    linear_combination hz
  have hn : x ^ (2 ^ 19 : ℕ) ≠ 1 := by
    intro he
    have hzero : ((2 : ℕ) : ZMod q) = 0 := by rw [Nat.cast_ofNat]; linear_combination hx - he
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 ((ZMod.natCast_eq_zero_iff _ _).1 hzero))
  have he : x ^ (2 ^ (19 + 1) : ℕ) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hx]
    norm_num
  have ho := orderOf_eq_prime_pow hn he
  have hlt := ZMod.orderOf_lt hq.one_lt x
  rw [ho] at hlt
  norm_num at hlt
  omega

theorem core25_data {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : 2 ^ 19 ∣ m) (hmpos : 13 ≤ m) :
    3 ∈ P ∧ (∀ p ∈ P, 3 ∣ p + 1 → 1000000 ≤ p) ∧ 13 ∈ P ∧ 7 ∈ P := by
  obtain ⟨S1, S2, S3, -, -, -, S7, S8⟩ := facts hP (hK5 2) E
  have hmod : (2 ^ m + 1) % 3 = 2 := by
    have h2 : 2 ∣ m := dvd_trans (by decide : 2 ∣ 2 ^ 19) hm
    obtain ⟨k, rfl⟩ := h2
    rw [pow_mul]
    have h4 : ∀ j : ℕ, (2 ^ 2) ^ j % 3 = 1 := by
      intro j
      induction j with
      | zero => norm_num
      | succ j hj => rw [pow_succ, Nat.mul_mod, hj]; norm_num
    have := h4 k
    omega
  obtain ⟨q, hq, hd, hq3⟩ := exists_prime_mod3 _ hmod
  have hn2 : q ≠ 2 := by
    rintro rfl
    have h2m : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have := (Nat.dvd_add_right h2m).mp hd
    omega
  have hlarge := prime_large hq hn2 hm hd
  have hqP := S2 q hq hn2 (by simp; omega) hd
  have hd3 : 3 ∣ q + 1 := by omega
  have g3 := S1 3 Nat.prime_three (by decide) (by decide) q hqP hd3
  have g13 := S7 13 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have g7 := S1 7 (by norm_num) (by norm_num) (by decide) 13 g13 (by norm_num)
  refine ⟨g3, ?_, g13, g7⟩
  intro p hp hpd
  rw [S3 3 Nat.prime_three (by decide) (by decide) p hp q hqP hpd hd3]
  exact hlarge

theorem lift_exp {m r : ℕ} (h : m % 2 ^ r = 0) (hn : m % 2 ^ (r + 1) ≠ 2 ^ r) : m % 2 ^ (r + 1) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [pow_succ] at hn ⊢
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · rw [show 2 ^ r * (2 * s) = 2 ^ r * 2 * s from by ring]
    exact Nat.mul_mod_right _ _
  · exfalso
    apply hn
    rw [show 2 ^ r * (2 * s + 1) = 2 ^ r * 2 * s + 2 ^ r from by ring, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by
      have : 0 < 2 ^ r := by positivity
      omega)

theorem divisibility {m : ℕ} (hm : m % 4 = 0)
    (hs : ∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      m % 2 ^ (r + 1) ≠ 2 ^ r) : 2 ^ 19 ∣ m := by
  have h2 : m % 2 ^ 2 = 0 := hm
  have h3 := lift_exp (r := 2) h2 (hs 2 (by decide))
  have h4 := lift_exp (r := 3) h3 (hs 3 (by decide))
  have h5 := lift_exp (r := 4) h4 (hs 4 (by decide))
  have h6 := lift_exp (r := 5) h5 (hs 5 (by decide))
  have h7 := lift_exp (r := 6) h6 (hs 6 (by decide))
  have h8 := lift_exp (r := 7) h7 (hs 7 (by decide))
  have h9 := lift_exp (r := 8) h8 (hs 8 (by decide))
  have h10 := lift_exp (r := 9) h9 (hs 9 (by decide))
  have h11 := lift_exp (r := 10) h10 (hs 10 (by decide))
  have h12 := lift_exp (r := 11) h11 (hs 11 (by decide))
  have h13 := lift_exp (r := 12) h12 (hs 12 (by decide))
  have h14 := lift_exp (r := 13) h13 (hs 13 (by decide))
  have h15 := lift_exp (r := 14) h14 (hs 14 (by decide))
  have h16 := lift_exp (r := 15) h15 (hs 15 (by decide))
  have h17 := lift_exp (r := 16) h16 (hs 16 (by decide))
  have h18 := lift_exp (r := 17) h17 (hs 17 (by decide))
  have h19 := lift_exp (r := 18) h18 (hs 18 (by decide))
  exact Nat.dvd_of_mod_eq_zero h19

theorem w25_hK : ∀ c : ℕ, c.Prime → c ∣ 5 ^ 2 → c ∈ ({5} : Finset ℕ) := fun c hc hd =>
  Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_five).mp (hc.dvd_of_dvd_pow hd))

/-- The weights. Along a kept edge `p -> c` (`c` the least odd prime factor of `p + 1` other
than `5`) they satisfy `(1 + 1 / c) * w p ≤ w c`; elsewhere `w x = (x + 1) / (x - 1)`. -/
theorem w25_bw_of_ne {x : ℕ} (h1 : x ≠ 3) (h2 : x ≠ 7) (h3 : x ≠ 13) (h4 : x ≠ 19) (h5 : x ≠ 37)
    (h6 : x ≠ 73) (h7 : x ≠ 31) (h8 : x ≠ 61) (h9 : x ≠ 127) :
    (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) x = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  dsimp only
  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6, if_neg h7, if_neg h8,
    if_neg h9]

theorem w25_bw_big {x : ℕ} (h : 127 < x) : (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) x = ((x : ℚ) + 1) / ((x : ℚ) - 1) :=
  w25_bw_of_ne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)

theorem w25_bw_special {x : ℕ} (h : (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) x ≠ ((x : ℚ) + 1) / ((x : ℚ) - 1)) :
    x = 3 ∨ x = 7 ∨ x = 13 ∨ x = 19 ∨ x = 37 ∨ x = 73 ∨ x = 31 ∨ x = 61 ∨ x = 127 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hcon
  exact h (w25_bw_of_ne h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem w25_bw_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ∧ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p = ((p : ℚ) + 1) / ((p : ℚ) - 1)
  · rw [h]
    exact ⟨one_add_le_B hp, le_refl _⟩
  · rcases w25_bw_special h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num

/-- A kept parent beyond `T > 127` carries the default weight, bounded by its value at `T`. -/
theorem w25_step_big {c T p : ℕ} (hT : 127 < T) (hTp : T ≤ p)
    (hnum : (1 + 1 / (c : ℚ)) * (((T : ℚ) + 1) / ((T : ℚ) - 1)) ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c) :
    (1 + 1 / (c : ℚ)) * (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c := by
  rw [w25_bw_big (by omega)]
  exact (mul_le_mul_of_nonneg_left (B_anti (by omega) hTp) (by positivity)).trans hnum

/-- The kept parents of `19`: `37`, or at least `151`. -/
theorem w25_next19 {p : ℕ} (hp : p.Prime) (hd : 19 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 19 ≤ c') :
    p = 37 ∨ 151 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 19 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `37`: `73`, or at least `739`. -/
theorem w25_next37 {p : ℕ} (hp : p.Prime) (hd : 37 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 37 ≤ c') :
    p = 73 ∨ 739 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 37 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `73` are at least `1459`. -/
theorem w25_next73 {p : ℕ} (hp : p.Prime) (hd : 73 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 73 ≤ c') :
    1459 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 73 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `31`: `61`, or at least `619`. -/
theorem w25_next31 {p : ℕ} (hp : p.Prime) (hd : 31 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 31 ≤ c') :
    p = 61 ∨ 619 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 31 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `61` are at least `487`. -/
theorem w25_next61 {p : ℕ} (hp : p.Prime) (hd : 61 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 61 ≤ c') :
    487 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 8 := by omega
  obtain rfl : p = 61 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The kept parents of `127` are at least `2539`. -/
theorem w25_next127 {p : ℕ} (hp : p.Prime) (hd : 127 ∣ p + 1)
    (hl : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → 127 ≤ c') :
    2539 ≤ p := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := hd
  have hk8 : k < 20 := by omega
  obtain rfl : p = 127 * k - 1 := by omega
  interval_cases k <;>
    first
    | omega
    | (norm_num at hp; done)
    | (have := hl 3 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | (have := hl 7 (by norm_num) (by norm_num) (by simp) (by decide); omega)
    | fail

/-- The weights are consistent along kept edges. -/
theorem w25_h4 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : 2 ^ 19 ∣ m) (hm43 : 43 ≤ m) :
    ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) p ≤ (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ)) c := by
  intro p hp c hc hd hl hne
  obtain ⟨-, -, F3, F4, -, -, F7, F8⟩ := facts hP w25_hK E
  have hpp := (hP p hp).1
  rcases w25_bw_special hne with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w25_step_big (T := 1000000) (by norm_num) ((core25_data hP E hm (by omega)).2.1 p hp hd) (by norm_num)
  · have h13 : 13 ∈ P := F7 13 (by norm_num) (by norm_num) (by simp) (by norm_num)
    obtain rfl : p = 13 :=
      F3 7 (by norm_num) (by norm_num) (by simp) p hp 13 h13 hd (by norm_num)
    norm_num
  · exact absurd hd (F8 13 (by norm_num) (by norm_num) (by simp) (by norm_num) p hp)
  · rcases w25_next19 hpp hd hl with rfl | h
    · norm_num
    · exact w25_step_big (T := 151) (by norm_num) h (by norm_num)
  · rcases w25_next37 hpp hd hl with rfl | h
    · norm_num
    · exact w25_step_big (T := 739) (by norm_num) h (by norm_num)
  · exact w25_step_big (T := 1459) (by norm_num) (w25_next73 hpp hd hl) (by norm_num)
  · rcases w25_next31 hpp hd hl with rfl | h
    · norm_num
    · exact w25_step_big (T := 619) (by norm_num) h (by norm_num)
  · exact w25_step_big (T := 487) (by norm_num) (w25_next61 hpp hd hl) (by norm_num)
  · exact w25_step_big (T := 2539) (by norm_num) (w25_next127 hpp hd hl) (by norm_num)

/-- The ledger of `5`: the numbers `p + 1`, `p` in a subset of `P`, hold at most two factors
`5` between them. -/
theorem w25_ledger {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    {T : Finset ℕ} (hT : T ⊆ P) : ¬ 5 ^ 3 ∣ ∏ p ∈ T, (p + 1) := by
  intro h
  have h1 : 5 ^ 3 ∣ ∏ p ∈ P, (p + 1) :=
    h.trans (Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hT)
  have h2 : 5 ^ 3 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by
    rw [← E]
    exact Dvd.dvd.mul_left h1 _
  have h3 : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
    have e : 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p = 5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
    rw [← e]
    exact h2
  have h4 : 5 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h3
  rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h4 with h | h
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
      (Nat.prime_five.dvd_of_dvd_pow h)
    omega
  · obtain ⟨p, hp, h5p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp h5p
    exact h5 (this ▸ hp)

theorem force_pair (hf : H1) {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (h5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p)
    (hm : 2 ^ 19 ∣ m) (hm43 : 43 ≤ m) : 19 ∈ P ∧ 79 ∈ P := by
  classical
  by_contra hpair
  let β : ℕ → ℚ := (fun x : ℕ => (if x = 3 then (4 / 3) * (1000001 / 999999) else if x = 7 then 16 / 13 else if x = 13 then 14 / 13 else if x = 19 then 800 / 729 else if x = 37 then 760 / 729 else if x = 73 then 740 / 729 else if x = 31 then 256 / 243 else if x = 61 then 248 / 243 else if x = 127 then 1280 / 1269 else ((x : ℚ) + 1) / ((x : ℚ) - 1) : ℚ))
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP w25_hK (by norm_num) E β
    (fun p hp => w25_bw_bounds (hP p hp).1.two_le) (w25_h4 hP E hm hm43)
  have hleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5 := fun q hq c hc h2 hd =>
    Finset.mem_singleton.mp (hLleaf q hq c hc h2 hd)
  have hpos : ∀ q ∈ L, 0 < β q := fun q hq =>
    lt_of_lt_of_le (by positivity) (w25_bw_bounds (hP q (hLP hq)).1.two_le).1
  let F := L.filter (fun q => 5 ∣ q + 1)
  have hfL : F ⊆ L := Finset.filter_subset _ _
  have hsum := hf F
    (fun q hq => ⟨(hP _ (hLP (hfL hq))).1, (Finset.mem_filter.mp hq).2, hleaf _ (hfL hq)⟩)
    (w25_ledger hP h5 E (hfL.trans hLP))
    (fun c => hpair ⟨hLP (hfL c.1), hLP (hfL c.2)⟩)
  have h5part : ∏ q ∈ F, β q ≤ (800 / 729) * (500 / 498) := by
    apply le_trans _ hsum
    apply Finset.prod_le_prod
    · intro q hq
      exact (hpos _ (hfL hq)).le
    · intro q hq
      split_ifs with he
      · subst q
        norm_num [β]
      · exact (w25_bw_bounds (hP _ (hLP (hfL hq))).1.two_le).2
  have hMpart : ∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    apply mersenne_bound
    · intro q hq
      exact (hP q (hLP (Finset.mem_filter.mp hq).1)).1
    · intro q hq
      obtain ⟨hqL, hq5⟩ := Finset.mem_filter.mp hq
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hq5 (hleaf q hqL c hc h2 hd ▸ hd))
    · intro q hq
      have hqL := (Finset.mem_filter.mp hq).1
      exact ⟨hpos q hqL, (w25_bw_bounds (hP q (hLP hqL)).1.two_le).2⟩
    · norm_num [β]
  have hM0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), β q :=
    Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le
  have hX : (∏ q ∈ L.filter (fun q => 5 ∣ q + 1), β q) *
      (∏ q ∈ L.filter (fun q => ¬ 5 ∣ q + 1), β q) ≤
      ((800 / 729) * (500 / 498)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047)) :=
    mul_le_mul h5part hMpart hM0 (by norm_num)
  rw [Finset.prod_filter_mul_prod_filter_not L (fun q => 5 ∣ q + 1) β] at hX
  have hX0 : (0 : ℚ) ≤ ∏ q ∈ L, β q := Finset.prod_nonneg fun q hq => (hpos q hq).le
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 43 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm43)
  have hKK : (((1 + 5 ^ 2 : ℕ) : ℚ) / ((5 ^ 2 : ℕ) : ℚ)) = 26 / 25 := by norm_num
  rw [hKK] at hmain
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ q ∈ L, β q ≤
      (1 + 1 / 2 ^ 43) * (26 / 25) *
        (((800 / 729) * (500 / 498)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) := by
    apply mul_le_mul _ hX hX0 (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by norm_num)
    linarith
  have h2 : (1 + 1 / (2 : ℚ) ^ 43) * (26 / 25) *
      (((800 / 729) * (500 / 498)) * ((β 3 * β 7 * β 31 * β 127) * (2048 / 2047))) < 2 := by
    norm_num [β]
  linarith



end OMA.FiveSquareFourDivides


open scoped BigOperators

private theorem five_leaf_small {q : ℕ} (hq : q.Prime) (h5 : 5 ∣ q + 1)
    (h3 : ¬ 3 ∣ q + 1) (hlt : q < 79) : q = 19 := by
  obtain ⟨k, hk⟩ := h5
  have hk0 : 1 ≤ k := by omega
  have hk15 : k ≤ 15 := by omega
  have he : q = 5 * k - 1 := by omega
  subst q
  interval_cases k <;> norm_num at *

private theorem five_leaf_small_one_factor {q : ℕ} (hq : q.Prime) (h5 : 5 ∣ q + 1)
    (hfac : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5)
    (h25 : ¬ 25 ∣ q + 1) (hlt : q < 499) : q = 19 ∨ q = 79 := by
  obtain ⟨k, hk⟩ := h5
  have hk0 : k ≠ 0 := by omega
  have hk99 : k ≤ 99 := by omega
  have hke : k = 2 ^ k.factorization 2 := by
    by_cases hk1 : k = 1
    · simp [hk1]
    have hall : ∀ c : ℕ, c.Prime → c ∣ k → c = 2 := by
      intro c hc hck
      by_contra hc2
      have hcd : c ∣ q + 1 := by rw [hk]; exact hck.mul_left 5
      have hc5 := hfac c hc hc2 hcd
      subst c
      apply h25
      rw [hk]
      exact mul_dvd_mul (dvd_refl (5 : ℕ)) hck
    obtain ⟨c, hc, hck⟩ := Nat.exists_prime_and_dvd hk1
    have h2k : 2 ∣ k := (hall c hc hck) ▸ hck
    have hfs : k.primeFactors = {2} := by
      ext d
      rw [Finset.mem_singleton, Nat.mem_primeFactors]
      exact ⟨fun ⟨hd, hdk, _⟩ => hall d hd hdk, fun hd => hd ▸ ⟨Nat.prime_two, h2k, hk0⟩⟩
    simpa only [hfs, Finset.prod_singleton] using Nat.prod_primeFactors_pow_factorization hk0
  let j := k.factorization 2
  change k = 2 ^ j at hke
  have hj6 : j ≤ 6 := by
    by_contra h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ j by omega)
    rw [← hke] at hpow
    norm_num at hpow
    omega
  have hqj : q = 5 * 2 ^ j - 1 := by omega
  subst q
  interval_cases j <;> norm_num at *

private theorem leaf_ratio_le {q b : ℕ} (hb : 2 ≤ b) (hq : b ≤ q) :
    (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (((b : ℚ) + 1) / ((b : ℚ) - 1)) := by
  have hb' : (2 : ℚ) ≤ b := by exact_mod_cast hb
  have hq' : (b : ℚ) ≤ q := by exact_mod_cast hq
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

/-- The first hypothesis of the five-divisible leaves reduction in PR 39683. -/
theorem five_divisible_leaf_bound (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ 5 ∣ q + 1 ∧
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 5))
    (hbudget : ¬ 5 ^ 3 ∣ ∏ q ∈ L, (q + 1)) (hpair : ¬ (19 ∈ L ∧ 79 ∈ L)) :
    (∏ q ∈ L, (if q = 19 then (800 / 729 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1))) ≤
      (800 / 729) * (500 / 498) := by
  let β := fun q : ℕ => if q = 19 then (800 / 729 : ℚ) else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  change (∏ q ∈ L, β q) ≤ _
  have hpow : 5 ^ L.card ∣ ∏ q ∈ L, (q + 1) := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := L) (fun _ => 5) (fun q => q + 1)
      (fun q hq => (hL q hq).2.1)
  have hcard : L.card ≤ 2 := by
    by_contra h
    exact hbudget ((Nat.pow_dvd_pow 5 (show 3 ≤ L.card by omega)).trans hpow)
  have hnonneg : ∀ q ∈ L, 0 ≤ β q := by
    intro q hq
    have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast (hL q hq).1.two_le
    dsimp [β]
    split_ifs
    · norm_num
    · exact div_nonneg (by positivity) (by linarith)
  by_cases h19 : 19 ∈ L
  · have h79 : 79 ∉ L := fun h => hpair ⟨h19, h⟩
    have hc : (L.erase 19).card ≤ 1 := by
      rw [Finset.card_erase_of_mem h19]
      omega
    have hbound : ∀ q ∈ L.erase 19, β q ≤ (500 / 498 : ℚ) := by
      intro q hq
      obtain ⟨hq19, hqL⟩ := Finset.mem_erase.mp hq
      have hq79 : q ≠ 79 := fun he => h79 (he ▸ hqL)
      obtain ⟨hqP, hq5, hqfac⟩ := hL q hqL
      have h25 : ¬ 25 ∣ q + 1 := by
        intro h
        have hsub : ({19, q} : Finset ℕ) ⊆ L := by simp [Finset.insert_subset_iff, h19, hqL]
        have hd : (19 + 1) * (q + 1) ∣ ∏ p ∈ L, (p + 1) := by
          have := Finset.prod_dvd_prod_of_subset _ _ (fun p => p + 1) hsub
          rwa [Finset.prod_pair hq19.symm] at this
        exact hbudget ((mul_dvd_mul (by decide : 5 ∣ 19 + 1) h).trans hd)
      have hge : 499 ≤ q := by
        by_contra h
        exact (five_leaf_small_one_factor hqP hq5 hqfac h25 (by omega)).elim hq19 hq79
      simp only [β, if_neg hq19]
      have hr := leaf_ratio_le (by decide) hge
      norm_num at hr ⊢
      exact hr
    rw [← Finset.mul_prod_erase L β h19]
    calc
      β 19 * (∏ q ∈ L.erase 19, β q) ≤ (800 / 729 : ℚ) * (500 / 498) ^ (L.erase 19).card := by
        rw [show β 19 = (800 / 729 : ℚ) by simp [β]]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod (fun q hq => hnonneg q (Finset.mem_of_mem_erase hq)) hbound
      _ ≤ _ := by interval_cases (L.erase 19).card <;> norm_num
  · have hbound : ∀ q ∈ L, β q ≤ (80 / 78 : ℚ) := by
      intro q hq
      have hq19 : q ≠ 19 := fun he => h19 (he ▸ hq)
      obtain ⟨hqP, hq5, hqfac⟩ := hL q hq
      have h3 : ¬ 3 ∣ q + 1 := fun hd => (by decide : 3 ≠ 5) (hqfac 3 Nat.prime_three (by decide) hd)
      have hge : 79 ≤ q := by
        by_contra h
        exact hq19 (five_leaf_small hqP hq5 h3 (by omega))
      simp only [β, if_neg hq19]
      have hr := leaf_ratio_le (by decide) hge
      norm_num at hr ⊢
      exact hr
    calc
      (∏ q ∈ L, β q) ≤ (80 / 78 : ℚ) ^ L.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_le_prod hnonneg hbound
      _ ≤ _ := by interval_cases L.card <;> norm_num



/-!
Kernel-checked frontier for the both-factors-of-five case of Erdős 1052, corresponding to H2 of PR 39683.
The checker is adapted from @aroth01's merged solution for the exponent-two-mod-four branch.
The frontier below starts with 3, 7, 13, 19 and 79, so 19 and 79 account for all factors of five.
-/

namespace OMA.FiveSquareSpentLedger

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => c != 13 && X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (decide (v % 3 = 2) && decide (v < 1000000))

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 3).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 3 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 25 * X.prod ≤ 26 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 3 == 0 then 0
  else if (5 ^ 2 * succProd X) % 5 ^ 3 == 0 then 1 else 2

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 64 + 1) * 26 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 64 * 25 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 26 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc13 : ∀ p ∈ P, ¬ 13 ∣ p + 1
  led : ¬ 5 ^ 3 ∣ ∏ p ∈ P, (p + 1)
  noSmallThree : ∀ p ∈ P, 3 ∣ p + 1 → 1000000 ≤ p
  hm : 64 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X) (h13 : c ≠ 13)
    (h : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true]
  exact ⟨h13, fun x hx hmod => h x hx (Nat.dvd_of_mod_eq_zero hmod)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 3 ∣ 5 ^ a * s) : 5 ^ 3 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX (fun e => C.hc13 p hp (e ▸ hcp)) fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 5 ^ 3 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    rcases h1 with (((h1 | h1) | h1) | ⟨f, -, ⟨hf1, hfp⟩, hmod⟩) | ⟨h3, hlt⟩
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · rcases (Nat.dvd_prime hpp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
    · exact (not_lt.mpr (C.noSmallThree p hp (by omega))) hlt

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 25 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 25 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (26 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 26 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 26 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 25 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 26 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 25 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 26 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 25 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX (fun e => C.hc13 q hqP (e ▸ (hg q).1))
      fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 3 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (26 / 25) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (26 / 25) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 6. Search trees as data, and their checker.

/-- A search tree: `U` and `L` are the two contradictions, `W N' F t` moves the closure to `N'` (with the factors
`F`) and goes on with `t`, `B y t1 t2` splits on whether `y` is a simple prime. -/
inductive T where
  | U : T
  | L : T
  | W : ℕ → List ℕ → T → T
  | B : ℕ → T → T → T

/-- The checker of a tree at the state `X`, `Y`, `N`. -/
def chk : T → List ℕ → List ℕ → ℕ → Bool
  | T.U, X, _, _ => upOk X
  | T.L, X, _, N => lowOk X N
  | T.W N' F t, X, Y, N => winOk X Y F N N' && chk t X Y N'
  | T.B y t1 t2, X, Y, N => decide (y ∉ X) && chk t1 (y :: X) Y N && chk t2 X (y :: Y) N

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (t : T) (X Y : List ℕ) (N : ℕ), chk t X Y N = true → St P X Y N → False
  | T.U, _, _, _, h, hs => up_kill C hs h
  | T.L, _, _, _, h, hs => low_kill C hs h
  | T.W N' F t, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true] at h
    exact sound C t X Y N' h.2 (extend C hs h.1)
  | T.B y t1 t2, X, Y, N, h, hs => by
    rw [chk, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hy : y ∈ P
    · exact sound C t1 (y :: X) Y N h.1.2 (incl hs hy h.1.1)
    · exact sound C t2 X (y :: Y) N h.2 (excl hs hy)

-- Shared windows and subtrees of the finite search certificate.
/-- A branch whose outcomes share the remaining certificate. -/
private def T.both (p : ℕ) (next : T) : T := .B p next next

private def window1 : T → T := T.W 131071 [3, 5, 7]

private def window2 : T → T := T.W 524221 [3, 5]

private def window3 : T → T := T.W 524287 []

private def window4 : T → T := T.W 524287 [3]

private def window5 : T → T := T.W 1048573 [3, 5]

private def window6 : T → T := T.W 1048573 [3, 5, 13, 17]

private def window7 : T → T := T.W 1048573 [3, 13, 17]

private def window8 : T → T := T.W 1048573 [13]

private def window9 : T → T := T.W 1153183 [3]

private def window10 : T → T := T.W 1281463 []

private def window11 : T → T := T.W 1281463 [3, 211]

private def window12 : T → T := T.W 1994623 [3, 5, 11, 23, 71, 211, 241, 659]

private def window13 : T → T := T.W 1994623 [3, 5, 11, 71, 211, 241, 659]

private def window14 : T → T := T.W 2096893 [3, 5, 7, 71]

private def window15 : T → T := T.W 2097145 [3, 5, 7, 59, 71, 211, 233, 241, 659]

private def window16 : T → T := T.W 2306365 [3, 5, 7, 71]

private def window17 : T → T := T.W 2306365 [3, 5, 7, 71, 233, 659]

private def window18 : T → T := T.W 2405791 [3, 5, 7, 23, 59, 71, 1109]

private def window19 : T → T := T.W 2405791 [3, 7]

private def window20 : T → T := T.W 2562925 [3, 5, 7, 13, 59, 71, 97]

private def window21 : T → T := T.W 2562925 [3, 5, 7, 13, 59, 71, 241]

private def window22 : T → T := T.W 2562925 [3, 5, 7, 13, 71]

private def window23 : T → T := T.W 2562925 [3, 5, 7, 23, 71]

private def window24 : T → T := T.W 2562925 [3, 5, 7, 59, 71, 241]

private def window25 : T → T := T.W 2562925 [3, 5, 7, 71]

private def window26 : T → T := T.W 2562943 []

private def window27 : T → T := T.W 3145721 [3, 5, 7, 11]

private def window28 : T → T := T.W 3145721 [5, 113]

private def window29 : T → T := T.W 3989245 [3, 5, 7, 13]

private def window30 : T → T := T.W 4193785 [3, 5, 7, 11, 13]

private def window31 : T → T := T.W 4194271 [3, 5]

private def window32 : T → T := T.W 4194271 [5, 7, 11, 13, 113]

private def window33 : T → T := T.W 4194271 [5, 41]

private def window34 : T → T := T.W 4811581 [3, 5, 7]

private def window35 : T → T := T.W 4811581 [3, 7]

private def window36 : T → T := T.W 4811647 [3]

private def window37 : T → T := T.W 4811647 [3, 5]

private def window38 : T → T := T.W 6290681 [3, 5]

private def window39 : T → T := T.W 8388541 [3, 5]

private def window40 : T → T := T.W 8388541 [3, 5, 137]

private def window41 : T → T := T.W 9225343 [3, 47]

private def window42 : T → T := T.W 9623161 [3, 5, 7, 13, 23, 47, 1873]

private def window43 : T → T := T.W 9623161 [3, 5, 47]

private def window44 : T → T := T.W 9623161 [3, 7, 47]

private def window45 : T → T := T.W 9623161 [3, 47]

private def window46 : T → T := T.W 9623167 [3, 7, 47]

private def window47 : T → T := T.W 9623167 [3, 47]

private def window48 : T → T := T.W 9623293 [3, 7, 47]

private def window49 : T → T := T.W 12581357 [3, 31]

private def window50 : T → T := T.W 15377563 []

private def window51 : T → T := T.W 15377657 [3, 5, 11, 31, 47]

private def window52 : T → T := T.W 16777183 [3, 5]

private def window53 : T → T := T.W 16777183 [3, 5, 7, 11, 31, 47, 71, 1531]

private def window54 : T → T := T.W 16777183 [3, 5, 7, 11, 31, 47, 1531]

private def window55 : T → T := T.W 16777183 [3, 5, 71, 1531]

private def window56 : T → T := T.W 16777183 [3, 113, 1447]

private def window57 : T → T := T.W 16777183 [3, 113, 1531]

private def window58 : T → T := T.W 16777183 [5, 7]

private def window59 : T → T := T.W 16777183 [71, 113, 1447]

private def window60 : T → T := T.W 19246333 [3, 5, 19, 71, 1531]

private def window61 : T → T := T.W 19502401 [3]

private def window62 : T → T := T.W 30755327 [3, 5, 11, 19, 43, 787]

private def window63 : T → T := T.W 33554167 [3]

private def window64 : T → T := T.W 33554167 [3, 5]

private def window65 : T → T := T.W 33554167 [3, 5, 19, 787]

private def window66 : T → T := T.W 33554167 [3, 229597]

private def window67 : T → T := T.W 41007103 [3, 5, 31]

private def window68 : T → T := T.W 41007103 [3, 31]

private def window69 : T → T := T.W 47868203 []

private def window70 : T → T := T.W 49938431 []

private def window71 : T → T := T.W 49938431 [3, 5, 7, 31]

private def window72 : T → T := T.W 49938431 [3, 5, 11, 31]

private def window73 : T → T := T.W 61513723 [5, 31]

private def window74 : T → T := T.W 66584065 [3, 5, 31]

private def window75 : T → T := T.W 67108333 [3, 5, 11, 31, 83]

private def window76 : T → T := T.W 67108333 [3, 5, 31]

private def window77 : T → T := T.W 67108351 [3]

private def window78 : T → T := T.W 67108351 [3, 5]

private def window79 : T → T := T.W 67108351 [3, 5, 29]

private def window80 : T → T := T.W 67108729 [3, 5, 31, 83]

private def window81 : T → T := T.W 76985287 [3]

private def window82 : T → T := T.W 82018303 [3]

private def window83 : T → T := T.W 82018303 [3, 163]

private def window84 : T → T := T.W 100663097 [5, 13, 41, 6761]

private def window85 : T → T := T.W 134216701 [3, 5]

private def window86 : T → T := T.W 134216701 [3, 5, 7]

private def window87 : T → T := T.W 134216701 [3, 5, 7, 19, 17291]

private def window88 : T → T := T.W 134216701 [3, 5, 19]

private def window89 : T → T := T.W 134216701 [3, 5, 163]

private def window90 : T → T := T.W 164036605 [3, 7, 13, 283, 367]

private def window91 : T → T := T.W 164036605 [3, 7, 31]

private def window92 : T → T := T.W 307941181 [3, 5, 7, 11]

private def window93 : T → T := T.W 536866807 [3, 5]

private def window94 : T → T := T.W 536866807 [3, 7]

private def window95 : T → T := T.W 656146417 [3, 5, 7, 233]

private def window96 : T → T := T.W 765891263 [3, 5, 233]

private def window97 : T → T := T.W 805304569 [3, 5, 7, 233]

private def window98 : T → T := T.W 1073733613 [3, 5, 7, 19, 233]

private def window99 : T → T := T.W 1073733613 [3, 5, 19, 233]

private def window100 : T → T := T.W 1073733613 [3, 7, 19, 233]

private def window101 : T → T := T.W 2147477503 [3]

private def window102 : T → T := T.W 2147483647 []

private def window103 : T → T := T.W 2147483647 [3]

private def window104 : T → T := T.W 2147483647 [3, 5]

private def window105 : T → T := T.W 2147483647 [3, 5, 17]

private def window106 : T → T := T.W 2147483647 [3, 7, 17]

private def window107 : T → T := T.W 2147483647 [3, 17]

private def window108 : T → T := T.W 4261412863 [3, 5, 11, 241]

private def window109 : T → T := T.W 4294967293 [3, 5]

private def window110 : T → T := T.W 4294967293 [3, 5, 7]

private def window111 : T → T := T.W 4294967293 [3, 5, 7, 17, 59, 33601]

private def window112 : T → T := T.W 4294967293 [3, 5, 7, 29, 33601]

private def window113 : T → T := T.W 4294967293 [3, 5, 7, 33601]

private def window114 : T → T := T.W 4294967293 [3, 5, 13, 17, 59]

private def window115 : T → T := T.W 4294967293 [3, 5, 13, 19, 33601]

private def window116 : T → T := T.W 4294967293 [3, 5, 17, 59, 33601]

private def window117 : T → T := T.W 4294967293 [3, 5, 19, 41, 33601]

private def window118 : T → T := T.W 4294967293 [3, 5, 53, 241]

private def window119 : T → T := T.W 4294967293 [3, 5, 241]

private def window120 : T → T := T.W 4294967293 [3, 5, 379, 33601]

private def window121 : T → T := T.W 8589934585 [3, 5, 7]

private def window122 : T → T := T.W 8589934585 [3, 5, 7, 761]

private def window123 : T → T := T.W 8589934585 [3, 5, 7, 761, 9241]

private def window124 : T → T := T.W 8589934585 [3, 5, 7, 9241]

private def window125 : T → T := T.W 8589934585 [3, 5, 9241]

private def window126 : T → T := T.W 17042530303 [3, 5, 7, 11, 1823]

private def window127 : T → T := T.W 17045651449 [3, 5, 7, 11, 1823]

private def window128 : T → T := T.W 17045651449 [3, 5, 7, 43, 1823]

private def window129 : T → T := T.W 19708239871 [3, 5, 7, 59]

private def window130 : T → T := T.W 39416479741 [3, 5, 7, 31, 33773]

private def window131 : T → T := T.W 261456134143 []

private def certificate86 : T :=
  (T.both 2147483647 T.L)

private def certificate87 : T :=
  (T.both 67108351 T.L)

private def certificate88 : T :=
  (T.both 33554167 T.L)

private def certificate89 : T :=
  (T.both 4194271 T.L)

private def certificate90 : T :=
  (T.both 8170488607 T.L)

private def certificate91 : T :=
  (T.W 1045696872445 [3, 5, 7, 17, 97] (T.W 2091393744889 [3, 5, 7, 13, 163, 7207] T.L))

private def certificate92 : T :=
  (T.W 402652285 [3, 5, 7, 11, 307] (T.W 805304569 [3, 5, 233] T.L))

private def certificate93 : T :=
  (T.both 153970591 T.L)

private def certificate57 : T :=
  (T.B 2147483647 (window110 T.L) T.L)

private def certificate58 : T :=
  (window106 certificate86)

private def certificate59 : T :=
  (T.W 307945471 [3, 5, 7] (T.both 307945471 T.L))

private def certificate60 : T :=
  (T.W 307945471 [3, 5, 7, 11] (T.both 307945471 T.L))

private def certificate61 : T :=
  (T.W 536866807 [3] (T.both 536866807 T.L))

private def certificate62 : T :=
  (T.W 61513723 [3, 31] (T.both 61513723 T.L))

private def certificate63 : T :=
  (T.W 1994623 [3, 5, 7, 11, 71] (T.both 1994623 T.L))

private def certificate64 : T :=
  (T.W 1048447 [3, 17] (T.both 1048447 T.L))

private def certificate65 : T :=
  (window90 (T.W 328073209 [3, 5, 13] (window95 T.L)))

private def certificate66 : T :=
  (window104 certificate86)

private def certificate67 : T :=
  (window50 (T.both 15377563 T.L))

private def certificate68 : T :=
  (window101 (T.both 2147477503 T.L))

private def certificate69 : T :=
  (T.W 4261412863 [3, 7] (T.both 4261412863 T.L))

private def certificate70 : T :=
  (T.W 2096893 [3, 5, 71] (T.both 2096893 T.L))

private def certificate71 : T :=
  (T.W 3936681887 [3, 5, 23, 43, 431, 691] (T.both 3936681887 T.L))

private def certificate72 : T :=
  (T.W 3063565051 [3] (T.both 3063565051 T.L))

private def certificate73 : T :=
  (T.W 261455619871 [3, 5, 11, 223, 619, 9259, 88093] (T.both 261455619871 T.L))

private def certificate74 : T :=
  (T.W 261455619871 [3, 5, 11, 31, 223, 9259, 88093] (T.both 261455619871 T.L))

private def certificate75 : T :=
  (T.W 67108351 [3, 5, 11, 83] certificate87)

private def certificate76 : T :=
  (T.W 153970591 [3, 7, 11, 19] certificate93)

private def certificate77 : T :=
  (window69 (T.both 47868203 T.L))

private def certificate78 : T :=
  (window63 certificate88)

private def certificate79 : T :=
  (T.W 8588877823 [] (T.both 8588877823 T.L))

private def certificate80 : T :=
  (T.W 30755125 [3, 5, 1259] (T.W 61510249 [3, 5, 29, 31] (T.W 123020497 [3, 5, 83] T.L)))

private def certificate81 : T :=
  (T.W 33554365 [3, 37, 227] (window80 (T.W 134217457 [3, 5, 13] T.L)))

private def certificate82 : T :=
  (window54 (T.both 16777183 T.L))

private def certificate83 : T :=
  (T.W 6291437 [5, 17] (T.both 6291437 T.L))

private def certificate84 : T :=
  (T.W 4811581 [3, 5, 7, 13, 113] (T.both 4811581 T.L))

private def certificate85 : T :=
  (T.W 1048447 [3, 5] (T.both 1048447 T.L))

private def certificate42 : T :=
  (T.W 1312292845 [3, 5, 7, 19, 29] (window105 certificate86))

private def certificate43 : T :=
  (T.B 6291437 (T.W 12582873 [3, 7, 11, 37, 47] T.L) (T.W 12582873 [3, 5, 7, 11, 13, 31, 37, 47] T.L))

private def certificate44 : T :=
  (T.B 6291437 (T.W 12582873 [3, 7, 11, 47] T.L) (T.W 12582873 [3, 5, 7, 11, 13, 31, 47, 107] T.L))

private def certificate45 : T :=
  (T.both 2147483647 (window109 T.L))

private def certificate46 : T :=
  (T.both 4194271 (T.W 8388541 [3] T.L))

private def certificate47 : T :=
  (T.both 536866807 (window99 T.L))

private def certificate48 : T :=
  (T.B 8170488607 (T.W 16340977213 [3, 5, 7, 53] T.L) (T.W 16340977213 [3, 5, 7, 53, 1447] T.L))

private def certificate49 : T :=
  (T.W 2147483647 [3, 5, 17, 14923] (T.B 2147483647 (T.W 4294967293 [3, 5, 7, 25217, 33601] T.L) T.L))

private def certificate50 : T :=
  (T.B 67108351 (T.W 134216701 [3, 11, 13] T.L) (T.W 134216701 [3, 11, 13, 349] T.L))

private def certificate51 : T :=
  (T.B 461911727 (T.W 923823453 [3, 5, 7, 233] T.L) (T.W 923823453 [3, 5, 7, 11, 113, 233, 3037,
    51349] T.L))

private def certificate52 : T :=
  (window69 (T.B 47868203 T.L (T.W 95736405 [3, 5, 11, 13, 17, 47, 83, 1201, 7669] T.L)))

private def certificate53 : T :=
  (T.B 5248876543 (T.W 10497753085 [3, 5, 7] T.L) (T.W 10497753085 [3, 5, 7, 31] T.L))

private def certificate54 : T :=
  (T.B 6291437 (T.W 12582873 [3, 7, 37, 47, 137] T.L) (T.W 12582873 [3, 5, 7, 11, 17, 31, 37, 47, 137]
    T.L))

private def certificate55 : T :=
  (T.B 6291437 (T.W 12582873 [3, 7, 47, 137] T.L) (T.W 12582873 [3, 5, 7, 11, 17, 31, 47, 107, 137]
    T.L))

private def certificate56 : T :=
  (T.B 1281463 (T.W 2562925 [3, 7, 23, 59, 71, 241] T.L) (T.W 2562925 [3, 5, 7, 23, 59, 71, 241] T.L))

private def certificate26 : T :=
  (T.W 2147483647 [3, 17, 61] (T.both 2147483647 (window110 T.L)))

private def certificate27 : T :=
  (T.W 536866807 [7] (T.both 536866807 (T.W 1073733613 [3, 5, 233] T.L)))

private def certificate28 : T :=
  (window94 (T.both 536866807 (window98 T.L)))

private def certificate29 : T :=
  (T.W 805300003 [] (T.both 805300003 (T.W 1610600005 [3, 5, 7, 727, 1483] T.L)))

private def certificate30 : T :=
  (window9 (T.both 1153183 (window17 T.L)))

private def certificate31 : T :=
  (T.W 55352057 [5, 7669] (T.B 55352057 (T.W 110704113 [3, 5] T.L) (T.W 110704113 [3, 5, 7, 17291]
    T.L)))

private def certificate32 : T :=
  (window57 (T.both 16777183 (T.W 33554365 [3, 11, 887] T.L)))

private def certificate33 : T :=
  (T.W 33292033 [3] (T.both 33292033 (T.W 66584065 [3, 5, 7, 31] T.L)))

private def certificate34 : T :=
  (window102 (T.both 2147483647 (T.W 4294967293 [3, 5, 17, 33601] T.L)))

private def certificate35 : T :=
  (T.W 2147483647 [3, 5, 7, 17, 14923] (T.both 2147483647 (T.W 4294967293 [3, 5, 7, 43, 431, 691,
    25217, 33601] T.L)))

private def certificate36 : T :=
  (window69 (T.B 47868203 (T.W 95736405 [3, 5, 17] T.L) (T.W 95736405 [3, 5, 11, 13, 17, 19, 29, 83,
    1201, 7669] T.L)))

private def certificate37 : T :=
  (window69 (T.B 47868203 (T.W 95736405 [3, 5] T.L) (T.W 95736405 [3, 5, 11, 13, 19, 29, 83, 1201,
    2707, 7669] T.L)))

private def certificate38 : T :=
  (T.W 4811581 [3, 5, 7, 13, 41] (T.both 4811581 (T.W 9623161 [3, 5, 23, 29, 47] T.L)))

private def certificate39 : T :=
  (window36 (T.both 4811647 (T.W 9623293 [3, 7, 47, 137] T.L)))

private def certificate40 : T :=
  (window11 (T.both 1281463 (window21 T.L)))

private def certificate41 : T :=
  (T.W 4194271 [5, 7, 13] (T.B 4194271 (T.W 8388541 [3, 5, 23, 71] T.L) (T.W 8388541 [3, 5, 23, 71,
    1873] T.L)))

private def certificate25 : T :=
  (T.B 461911727 (T.W 923823453 [3, 5, 233] T.L) (window96 (T.both 765891263 T.L)))

private def certificate21 : T :=
  (T.W 67108351 [3, 11] (T.B 67108351 (window89 (T.W 268433401 [3, 5, 7, 31] T.L)) (window89 (T.W
    268433401 [3, 5, 7] T.L))))

private def certificate22 : T :=
  (window73 (T.both 61513723 (T.W 123027445 [3, 5, 17] (T.W 246054889 [3, 5, 7, 3701] T.L))))

private def certificate23 : T :=
  (window57 (T.both 16777183 (T.W 33554365 [3, 5, 887] (T.W 67108729 [3, 5, 11, 31] T.L))))

private def certificate24 : T :=
  (T.W 2562943 [5, 7] (T.B 2562943 (T.W 5125885 [3, 5, 11, 13, 229] T.L) (T.W 5085841 [3, 5, 11, 13,
    229] (T.both 5085841 T.L))))

private def certificate19 : T :=
  (T.both 1301975287 certificate66)

private def certificate20 : T :=
  (T.B 19502401 (T.W 33554167 [3, 5, 19] certificate88) (T.W 30755327 [3, 5, 11, 19] (T.both 30755327
    T.L)))

private def certificate6 : T :=
  (T.W 1048573 [3, 13, 17, 179] (T.both 1048573 certificate63))

private def certificate7 : T :=
  (T.W 1301975287 [] (T.both 1301975287 (T.W 2147483647 [7, 137] certificate86)))

private def certificate8 : T :=
  (window102 (T.both 2147483647 (T.W 3905925791 [3, 5, 19, 431] (T.both 3905925791 T.L))))

private def certificate9 : T :=
  (T.W 2562943 [3, 5, 7] (T.both 2562943 (T.W 3145721 [11] (T.both 3145721 T.L))))

private def certificate10 : T :=
  (window102 (T.both 2147483647 (T.W 4261412863 [3, 7, 11] (T.both 4261412863 T.L))))

private def certificate11 : T :=
  (T.W 4194271 [5] (T.B 4194271 (T.W 6291437 [3, 5, 73] (T.both 6291437 T.L)) (T.W 6291437 [3, 5, 73,
    1873] (T.both 6291437 T.L))))

private def certificate12 : T :=
  (window9 (T.both 1153183 (window14 (T.both 2096893 T.L))))

private def certificate13 : T :=
  (window102 (T.both 2147483647 (T.W 3936681887 [3, 5, 23, 43, 73, 431] (T.both 3936681887 T.L))))

private def certificate14 : T :=
  (T.W 39411668161 [3, 31, 33773] (T.both 39411668161 (T.W 51539607551 [3, 5] (T.both 51539607551
    T.L))))

private def certificate15 : T :=
  (T.W 156019207 [] (T.both 156019207 (T.W 201325001 [5] (T.both 201325001 T.L))))

private def certificate16 : T :=
  (T.W 19502401 [3, 1259] (T.B 19502401 (window65 certificate88) (window62 (T.both 30755327 T.L))))

private def certificate17 : T :=
  (window61 (T.B 19502401 (T.W 33554167 [3, 5, 13, 19, 787] certificate88) (T.W 30755327 [3, 5, 11,
    13, 19, 43, 787] (T.both 30755327 T.L))))

private def certificate18 : T :=
  (T.W 3145721 [7, 113] (T.B 3145721 (window35 (T.both 4811581 T.L)) (T.W 4811581 [3, 5, 7, 13]
    (T.both 4811581 T.L))))

private def certificate4 : T :=
  (T.both 2147477503 (window102 (T.both 2147483647 (window110 T.L))))

private def certificate5 : T :=
  (T.B 2147477503 (window102 certificate45) (window102 (T.both 2147483647 (T.W 4294967293 [3, 5, 19]
    T.L))))

private def certificate1 : T :=
  (window9 (T.both 1153183 (window10 (T.both 1281463 (window25 T.L)))))

private def certificate2 : T :=
  (window9 (T.both 1153183 (window10 (T.both 1281463 (window22 T.L)))))

private def certificate3 : T :=
  (window102 (T.B 2147483647 (T.W 3063565051 [3] (T.both 3063565051 (T.W 6127130101 [3, 5, 7, 9241]
    T.L))) (T.W 3063565051 [3] (T.both 3063565051 (T.W 6127130101 [3, 5, 7] T.L)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk1 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [73, 61, 37, 31, 3, 7, 13, 19, 79] [5] 73) : False := by
  exact sound C
    (.W 127 [11] (.B 127 .U (.W 157 [5] (.B 157 (.W 313 [3] (.B 313 .U (.W 487 [] (.B 487 .U (.W 973 [3,
    7, 11] (.W 1945 [3, 5] (.W 1951 [] (.B 1951 .U (.W 3901 [3, 5, 23] (.W 5023 [3] (.B 5023 .U (.W
    8191 [37] (.B 8191 .U (.W 9343 [5] (.B 9343 .U (.W 18685 [3] (.W 22921 [3, 5, 107] (.B 22921 (.W
    31231 [] (.B 31231 (.W 45841 [7] (.B 45841 (.W 91681 [3, 7] (.W 131071 [3, 17] (.B 131071 .U (.W
    262141 [3, 13] (.W 366727 [3] (.B 366727 (window4 (.B 524287 .U (.W 1048573 [7, 97] (.W 2097145
    [3, 71, 373] (.W 4194289 [5, 7, 13, 17] (.W 8388577 [3, 5, 19, 103] (.W 8801447 [47] (.B 8801447
    (.W 17602893 [3, 11] (.W 35205785 [3, 31] .L)) (.W 11992703 [1567] (.B 11992703 (.W 23985405 [3]
    .L) (.W 23985405 [3, 5, 11] .L))))))))))) (window4 (.B 524287 (.W 1048573 [3, 97] (.B 1048573
    (.W 1466911 [3, 7] (.B 1466911 .U (.W 2933821 [3, 5, 7, 13, 71, 373] (.W 5867641 [3, 5, 7, 13]
    (.W 5867647 [] (.B 5867647 (.W 6291437 [103] (.B 6291437 .U (.W 11992703 [3, 5, 7, 19, 47] (.B
    11992703 (.W 23985405 [3] (.W 47970809 [3, 5, 31] (.W 95941617 [3, 7] (.W 191883233 [3, 7, 13]
    (.W 383766465 [3, 61] .L))))) (.W 23985405 [3, 5, 11] (.W 47970809 [3, 5, 13, 19, 29, 31, 163]
    (.W 95941617 [3, 5, 19, 23, 53, 7669] (.W 191883233 [3, 5, 7, 13, 19, 1429] .L)))))))) (.W
    6291437 [103] (.B 6291437 (.W 12582873 [3, 47] (.W 25165745 [3, 11, 17] (.W 50331489 [3, 19, 31]
    (.W 100662977 [3, 19, 29] .L)))) (.W 11992703 [3, 5, 7, 47] (.B 11992703 (.W 23985405 [3, 17]
    (.W 47970809 [3, 5, 31] (.W 95941617 [3, 7, 29] .L))) (.W 23985405 [3, 5, 11, 17, 53] (.W
    47970809 [3, 5, 13, 19, 29, 31, 67] .L)))))))))))) (.W 1466911 [3, 7] (.B 1466911 (.W 2933821
    [3, 7, 71, 373] (.W 3145721 [5, 11] (.B 3145721 (.W 6291441 [3, 7] (.W 12582881 [3, 17, 47] (.W
    25165761 [3, 11, 19] (.W 46941151 [3, 31] (.both 46941151 .L))))) (.W 6291441 [3, 5, 7, 13, 103]
    (.W 11992703 [3, 5, 17, 23, 47] (.B 11992703 (.W 16777183 [] (.both 16777183 (.W 33554365 [3]
    .L))) (.W 16777183 [11, 47] (.B 16777183 (.W 17602931 [3] (.B 17602931 (.W 35205861 [3, 5, 31]
    .L) (.W 35205861 [3, 5, 19, 29, 31] .L))) (.W 17602931 [3] (.B 17602931 (.W 35205861 [3, 31] .L)
    (.W 35205861 [3, 5, 19, 29, 31] .L))))))))))) (.W 2933821 [3, 7, 13, 71, 373] (.W 3145721 [3, 5]
    (.B 3145721 (.W 5867647 [3, 7] (.B 5867647 (.W 11735293 [3, 47] (.W 23470585 [3, 11, 19] .L))
    (.W 11735293 [3, 47] .L))) (.W 5867647 [3, 5, 7, 13] (.B 5867647 (.W 11735293 [3, 5, 23, 47,
    103] .L) (.W 11735293 [3, 5, 7, 23, 47, 103] .L)))))))))) (.W 1048573 [3, 97] (.W 1466911 [3, 7]
    (.B 1466911 (.W 2933821 [3, 7, 71, 373] (.W 5867641 [3, 5, 7, 11, 13] .L)) (.W 2933821 [3, 7,
    13, 71, 373] (.W 5867641 [3, 5, 7, 13] .L))))))))))))) (.W 91681 [3, 7] (.W 131071 [3] (.B
    131071 (.W 262141 [13, 29] (.W 524281 [3, 11] (window4 (.both 524287 (.W 1048573 [13, 83, 97]
    .L))))) (.W 262141 [13, 29] (.W 524281 [3] .L))))))) (.W 45841 [7] (.B 45841 (.W 91681 [3] (.W
    131071 [11, 17] (.B 131071 (.W 262141 [3] (.W 366727 [3, 11] (.B 366727 (.W 499711 [] (.B 499711
    (window4 (.both 524287 (.W 1048573 [7, 13, 173] .L))) .L)) (.W 499711 [] (.both 499711 .L)))))
    (.W 262141 [3] (.W 366727 [3] (.both 366727 .L)))))) (.W 91681 [3] (.W 131071 [3, 11] (.both
    131071 (.W 262141 [3, 29] .L)))))))) (.W 31231 [] (.B 31231 (.W 62461 [3, 5, 7] (.W 124921 [3,
    7, 31, 277] (.W 131071 [3] (.B 131071 (.W 149503 [] (.both 149503 (.W 299005 [3, 11, 13] .L)))
    (.W 149503 [] (.both 149503 (.W 299005 [3, 13] .L))))))) (.W 62461 [3, 5, 7] (.W 124921 [3, 5,
    31, 277] .L)))))))))))))))))))))) (.W 313 [3] (.W 487 [3] (.B 487 (.W 631 [7, 11] (.B 631 (.W
    1261 [3, 7] (.W 2521 [3, 5, 13, 23] (.W 5041 [3, 5] .L))) (.W 1261 [3, 7] (.W 2521 [3, 5, 23]
    (.W 5041 [3, 5, 7] .L))))) (.W 631 [7, 11] (.B 631 (.W 1261 [3] (.W 1951 [13] (.both 1951 (.W
    3901 [3, 5, 23] .L)))) (.W 1261 [3] (.W 1951 [3] (.B 1951 (.W 3901 [5, 7, 23] .L) .L))))))))))))
    [73, 61, 37, 31, 3, 7, 13, 19, 79] [5] 73 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk2 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [9397, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 9397) : False := by
  exact sound C
    .U
    [9397, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 9397 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk3 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [15583, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [9397, 73, 5] 15583) : False := by
  exact sound C
    (.W 16381 [5] (.B 16381 .U (.W 20023 [3, 19] (.B 20023 .U (.W 37591 [3, 5, 7] (.B 37591 (.W 75181
    [3, 7] (.B 75181 .U (window1 (.B 131071 (.W 262111 [3] (.B 262111 .U (.W 524221 [3, 5, 7, 11]
    (window4 (.B 524287 (.W 1048447 [3] (.B 1048447 .U (window8 (.B 1048573 .U (.W 1994623 [3, 5, 7,
    11, 23, 71, 211, 241, 659] (.B 1994623 .U (.W 3145721 [3, 5, 7, 11, 61] (.B 3145721 .U (.W
    4194271 [3, 5, 7, 13] (.B 4194271 .U (window37 (.B 4811647 .U (.W 9623293 [3, 5, 11, 13, 23, 47,
    107, 1609, 1873] (.W 11967743 [3] (.B 11967743 (.W 16777183 [71, 1531] (.B 16777183 (.W 33554365
    [3, 5, 7] (.W 67108351 [3, 5, 11, 31, 709] (.B 67108351 (window83 (.B 82018303 (.W 164036605 [3,
    7, 19, 31] (.W 307945471 [3, 5, 7] (.B 307945471 (.W 536866807 [3] (.B 536866807 (.W 656146423
    [5, 23, 233] (.B 656146423 .U (.W 765935551 [] (.B 765935551 .U (.W 1531871101 [3, 19, 29]
    (window107 (.B 2147483647 (window112 (window125 (.W 17179869169 [3, 7, 17, 19, 59] (.W
    34359738337 [3, 5, 33773] .L)))) (window112 (.W 8589934585 [3, 5] (.W 17179869169 [3, 7, 17, 19,
    59] .L)))))))))) (.W 656146423 [5, 23, 233] (.B 656146423 (.W 765935551 [] (.B 765935551 (.W
    1531871101 [3, 5, 19] (.W 2147483647 [3, 7, 17, 61] (.B 2147483647 .U (.W 4294967293 [3, 7,
    33601] (.W 8589934585 [3, 5, 11, 761, 1613] (.W 17179869169 [3, 7, 17] (.W 24509937631 [3, 5]
    (.B 24509937631 (.W 39417020287 [3, 11, 31, 33773] (.B 39417020287 (.W 78834040573 [3, 7, 11]
    (.both 78834040573 (.W 157668081145 [3, 5, 7, 223, 9871] .L))) (.W 78834040573 [3, 7, 11] (.W
    157668081145 [3, 5, 7, 223, 9871] .L)))) (.W 39417020287 [3, 11, 31, 33773] (.B 39417020287 (.W
    78834040573 [3, 11] (.both 78834040573 (.W 157668081145 [3, 5, 7, 23, 223, 9871] .L))) (.W
    78834040573 [3, 11] (.W 157668081145 [3, 5, 7, 23, 223, 9871] .L)))))))))))) (.W 1531871101 [3,
    5, 19] (window106 (.B 2147483647 (.W 4294967293 [3, 7, 29, 33601] (.W 8589934585 [3, 5, 761,
    1613, 9241] (.W 17179869169 [3, 7, 17] (.W 34359738337 [3, 5, 11, 33773] .L)))) (.W 4294967293
    [3, 7, 29, 33601] (.W 8589934585 [3, 5, 761, 1613] (.W 17179869169 [3, 7, 17] .L)))))))) (.W
    765935551 [] (.B 765935551 (.W 1531871101 [3, 19] (.W 2147483647 [3, 7, 17, 61] (.B 2147483647
    (window113 (.W 8589934585 [3, 5, 11, 761, 9241] (.W 17179869169 [3, 7, 17, 19] .L))) (window113
    (.W 8589934585 [3, 5, 11, 761] (.W 17179869169 [3, 7, 17, 19] .L)))))) (.W 1531871101 [3, 19]
    (window106 (.B 2147483647 (window112 (.W 8589934585 [3, 5, 761, 9241] .L)) (window112 (.W
    8589934585 [3, 5, 761] .L))))))))))) (.W 536866807 [3] (.B 536866807 (.W 656146423 [3, 5, 11,
    233] (.B 656146423 (.W 765935551 [] (.B 765935551 (.W 1531871101 [3, 5, 7, 19, 29] (.W
    2147483647 [3, 17, 61] (.B 2147483647 (window113 (.W 8589934585 [3, 5, 11, 23, 1613, 9241] (.W
    9853052191 [3, 7] (.B 9853052191 (.W 19706104381 [3, 5, 59] .L) (.W 19706104381 [3, 5, 7, 59]
    .L))))) (window113 (.W 8589934585 [3, 5, 11, 23, 1613] (.W 9853052191 [7] (.B 9853052191 .L (.W
    19706104381 [3, 7, 59] .L)))))))) (.W 1531871101 [3, 5, 7, 19, 29] (window107 (.B 2147483647
    (window112 (.W 8589934585 [3, 5, 23, 1613, 9241] .L)) (window112 (.W 8589934585 [3, 5, 23, 1613]
    .L))))))) (.W 765935551 [] (.B 765935551 (.W 1531871101 [3, 7, 19, 29] (.W 2147483647 [3, 17,
    61] (.B 2147483647 (window113 (.W 8589934585 [3, 5, 11, 23, 9241] .L)) (window113 (.W 8589934585
    [3, 5, 11, 23] .L))))) (.W 1531871101 [3, 7, 19, 29] (window107 (.B 2147483647 (window112 (.W
    8589934585 [3, 5, 23, 9241] .L)) (window112 .L)))))))) (.W 656146423 [3, 5, 11, 233] (.B
    656146423 (.W 765935551 [] (.B 765935551 (.W 1531871101 [3, 5, 7, 19] (.W 2147483647 [3, 7, 17,
    61] (.B 2147483647 (.W 4294967293 [3, 7, 33601] (.W 8589934585 [3, 5, 11, 23, 761, 1613, 9241]
    .L)) (.W 4294967293 [3, 7, 33601] (.W 8589934585 [3, 5, 11, 23, 761, 1613] .L))))) (.W
    1531871101 [3, 5, 7, 19] (window106 (.both 2147483647 (.W 4294967293 [3, 7, 29, 33601] .L))))))
    (.W 765935551 [] (.B 765935551 (.W 1531871101 [3, 7, 19] (.W 2147483647 [3, 7, 17, 61] (.both
    2147483647 (window113 .L)))) (.W 1531871101 [3, 7, 19] (window106 (.both 2147483647 (window112
    .L))))))))))))) (.W 164016583 [3, 7, 19, 31] (.B 164016583 (.W 307945471 [3, 7] (.B 307945471
    (window93 (.B 536866807 (.W 765935551 [3, 5, 23, 233] (.B 765935551 (.W 1312132663 [3, 29]
    (.both 1312132663 certificate26)) (.W 1312132663 [3, 29] (.B 1312132663 (window107 (.both
    2147483647 (.W 4294967293 [3, 5, 7, 29] .L))) (window107 (.B 2147483647 (.W 4294967293 [3, 5, 7,
    29] .L) .L)))))) (.W 765935551 [3, 5, 23, 233] (.B 765935551 (.W 1312132663 [3] (.B 1312132663
    (.W 2147483647 [7, 17, 61] certificate57) (.W 2147483647 [7, 17, 61] (.B 2147483647 (.W
    4294967293 [3, 7] .L) .L)))) (.W 1312132663 [3] (.both 1312132663 certificate58)))))) (window93
    (.B 536866807 (.W 765935551 [3, 5, 233] (.B 765935551 (.W 1312132663 [3, 7, 29] (.both
    1312132663 (.W 2147483647 [3, 17, 61] certificate86))) (.W 1312132663 [3, 7, 29] (.both
    1312132663 (window107 certificate86))))) (.W 765935551 [3, 5, 233] (.B 765935551 (.W 1312132663
    [3, 7] (.B 1312132663 (.W 2147483647 [7, 17, 61] certificate86) .L)) (.W 1312132663 [3, 7]
    (.both 1312132663 .L)))))))) (.W 307945471 [3, 5, 7] (.B 307945471 (window93 (.B 536866807 (.W
    765935551 [3, 5, 23, 233] (.both 765935551 (.W 1531871101 [3, 7, 19, 29] .L))) (.W 765935551 [3,
    5, 23, 233] (.both 765935551 (.W 1531871101 [3, 7, 19] .L))))) (window93 (.B 536866807 (.W
    765935551 [3, 5, 11, 19, 233] (.both 765935551 (.W 1531871101 [3, 7, 19, 29] .L))) (.W 765935551
    [3, 5, 11, 19, 233] (.both 765935551 (.W 1531871101 [3, 7, 19] .L))))))))))) (window83 (.B
    82018303 (.W 164036605 [3, 7, 19] (.W 307945471 [3, 5, 7, 11] (.B 307945471 (.W 615890941 [3, 5,
    233] (.W 656146423 [23] (.B 656146423 (.W 765935551 [] (.both 765935551 (.W 1531871101 [3, 5,
    19, 8941] .L))) (.W 765935551 [] (.both 765935551 (.W 1531871101 [3, 19, 8941] .L)))))) (.W
    615890941 [3, 5, 11, 233] (.W 656146423 [3] (.B 656146423 (.W 765935551 [] (.both 765935551 (.W
    1531871101 [3, 5, 7, 19, 8941] .L))) (.W 765935551 [] (.B 765935551 (.W 1531871101 [3, 7, 19,
    8941] .L) .L)))))))) (.W 164016583 [3, 7, 19] (.B 164016583 (.W 307945471 [3, 7, 11] (.both
    307945471 (.W 615890941 [3, 5, 233] .L))) (.W 307945471 [3, 5, 7, 11] (.B 307945471 (.W
    615890941 [3, 5, 233] .L) (.W 615890941 [3, 5, 11, 233] .L)))))))))) (.W 33554365 [3, 5, 7] (.W
    67108351 [3, 5, 11, 31, 709] (.B 67108351 (.W 82018303 [3, 5, 163] (.B 82018303 (window91
    certificate59) (.W 164016583 [3, 7, 31] (.B 164016583 (.W 307945471 [3, 7] (.both 307945471 .L))
    certificate59)))) (.W 82018303 [3, 5, 163] (.B 82018303 (.W 164036605 [3, 7] certificate60) (.W
    164016583 [3, 7] (.B 164016583 .L certificate60))))))))) (.W 14434943 [5, 11, 47] (.B 14434943
    (.W 16777183 [3, 71, 1531] (.B 16777183 (.W 33554365 [3, 5, 229597] (.W 67108351 [3, 5, 11, 31,
    239] (.B 67108351 (.W 82018303 [3, 7] (.B 82018303 (.W 164036605 [3, 5, 7, 19, 31] (.W 230959087
    [5] (.B 230959087 (.W 461918173 [3, 5, 7] (.B 461918173 (window94 (.B 536866807 (.W 656146423
    [5, 233] (.both 656146423 certificate42)) (.W 656146423 [5, 233] (.both 656146423 (.W 1312292845
    [3, 5, 7, 19] .L))))) (window94 (.B 536866807 (.W 656146423 [5, 233] (.both 656146423 (.W
    1312292845 [3, 7, 19, 29] .L))) (.W 656146423 [5, 233] (.both 656146423 (.W 1312292845 [3, 7,
    19] .L))))))) (.W 461918173 [3, 5, 7] (window94 (.B 536866807 (.W 656146423 [5, 233] (.B
    656146423 (.W 923836351 [] (.both 923836351 (.W 1847672701 [3, 5, 7, 19, 29] .L))) (.W 923836351
    [] (.both 923836351 .L)))) (.W 656146423 [5, 233] (.both 656146423 (.W 923836351 [] (.both
    923836351 .L)))))))))) (.W 164016583 [3, 5, 7, 19, 31] (.B 164016583 (.W 230959087 [] (.B
    230959087 (.W 461918173 [3, 5] (.both 461918173 certificate27)) (.W 461918173 [3, 5] (window94
    (.B 536866807 (.W 923836351 [3, 5, 233] (.both 923836351 .L)) .L))))) (.W 230959087 [3] (.B
    230959087 (.W 312033991 [3, 5, 7] (.B 312033991 (.W 461918173 [] (.B 461918173 (.W 536866807 [3]
    (.both 536866807 (.W 1073733613 [5, 19, 233, 277] .L))) (.W 536866807 [3] (.both 536866807 (.W
    1073733613 [3, 5, 19, 233, 277] .L))))) (.W 461918173 [3, 5] (.both 461918173 certificate28))))
    (.W 312033991 [3, 5, 7] (.B 312033991 certificate61 (.W 536866807 [3, 5, 7] (.both 536866807
    .L)))))))))) (.W 82018303 [3, 7] (.B 82018303 (.W 164036605 [3, 5, 7, 19] (.W 230959087 [5] (.B
    230959087 (.W 461918173 [3, 5, 7, 11] (.both 461918173 (.W 656146423 [3, 5, 7, 233] (.both
    656146423 .L)))) (.W 461918173 [3, 5, 7, 11] .L)))) (.W 164016583 [3, 5, 7, 19] (.B 164016583
    (.W 230959087 [] (.both 230959087 (.W 461918173 [3, 5, 11] .L))) (.W 230959087 [3] (.B 230959087
    (.W 312033991 [3, 5, 7, 11] (.B 312033991 (.W 461918173 [] (.both 461918173 .L)) (.W 461918173
    [3, 5] (.both 461918173 .L)))) (.W 312033991 [3, 5, 7, 11] (.B 312033991 (.W 624067981 [3, 5,
    233] .L) (.W 624067981 [3, 5, 7, 233] .L)))))))))))) (.W 33554365 [3, 5, 229597] (.W 67108351
    [3, 5, 11, 31, 239] (.B 67108351 (.W 82018303 [3, 5, 7] (.B 82018303 (.W 164036605 [3, 5, 7, 31]
    (.W 230959087 [5] (.both 230959087 .L))) (.W 164016583 [3, 5, 7, 31] (.B 164016583 .L (.W
    230959087 [3] (.both 230959087 .L)))))) (.W 82018303 [3, 5, 7] (.B 82018303 (.W 164036605 [3, 5,
    7] (.W 230959087 [5] (.both 230959087 .L))) (.W 164016583 [3, 5, 7] (.both 164016583 .L)))))))))
    (.W 15378431 [] (.B 15378431 (.W 16777183 [3, 71, 1531] (.B 16777183 (.W 33554365 [3, 7, 229597]
    (.W 61513723 [3, 5, 31] (.B 61513723 (.W 67108351 [3, 11] (.B 67108351 (window89 (.W 268433401
    [3, 5, 7, 19, 31] (.W 307945471 [3] (.B 307945471 (.W 536866807 [3, 7, 11] (.both 536866807 (.W
    1073733613 [3, 5, 7, 19, 23, 233] .L))) (.W 536866807 [3, 7, 11] (.both 536866807 (.W 1073733613
    [3, 5, 7, 11, 19, 233] .L))))))) (window89 (.W 268433401 [3, 5, 7, 19] (.W 307945471 [3, 11]
    (.both 307945471 (.W 615890941 [3, 5, 7, 11, 233] .L))))))) (.W 67108351 [3, 11] (.B 67108351
    (window89 (.W 268433401 [3, 5, 7, 19, 31] (.W 307945471 [3] (.both 307945471 (window94 (.both
    536866807 .L)))))) (window89 (.W 268433401 [3, 5, 7, 19] (.W 307945471 [3, 11] (.B 307945471 (.W
    615890941 [3, 5, 7, 233] .L) (.W 615890941 [3, 5, 7, 11, 233] .L)))))))))) (.W 33554365 [3, 7,
    229597] (.W 61513723 [3, 31] (.both 61513723 certificate21))))) (.W 16777183 [3, 71, 1531] (.B
    16777183 (.W 23935487 [3, 5, 7] (.B 23935487 (.W 47870973 [3, 5, 31] (.W 67108351 [3, 11] (.B
    67108351 (window83 (.B 82018303 (.W 164036605 [3, 7, 19, 31] (.W 307945471 [3, 5, 7] (.both
    307945471 (.W 382967791 [3] (.both 382967791 .L))))) (.W 164016583 [3, 7, 19, 31] (.B 164016583
    (.W 307945471 [3] (.both 307945471 .L)) certificate59)))) (window83 (.B 82018303 (.W 164036605
    [3, 7, 19] certificate60) (.W 164016583 [3, 7, 19] (.B 164016583 (.W 307945471 [3, 11] (.both
    307945471 .L)) certificate60))))))) (.W 47870973 [3, 5, 19, 31, 233, 269, 499, 787, 229597] (.W
    67108351 [3, 5, 11, 97, 1201, 7669] (.B 67108351 (.W 82018303 [3, 7, 163] (.B 82018303 (.W
    100663097 [43, 6761] (.B 100663097 (.W 201326193 [3, 5, 7, 31] .L) (.W 201326193 [3, 5, 7, 11,
    13, 19, 31] .L))) (.W 100663097 [43, 6761] (.B 100663097 (.W 164016583 [3, 5, 7, 31] (.B
    164016583 .L certificate59)) (.W 164016583 [3, 5, 7, 11, 19, 31, 137] (.B 164016583 (.W
    307945471 [3, 5, 13, 29, 1223] (.both 307945471 .L)) (.W 307945471 [3, 5, 7, 13, 29, 83, 1223]
    (.both 307945471 .L)))))))) (.W 82018303 [3, 7, 163] (.B 82018303 (.W 100663097 [7, 43, 6761]
    (.B 100663097 (.W 201326193 [3, 5, 7] .L) (.W 201326193 [3, 5, 7, 11, 13, 19] .L))) (.W
    100663097 [7, 43, 6761] (.B 100663097 (.W 164016583 [3, 5, 7] (.both 164016583 .L)) (.W
    164016583 [3, 5, 7, 11, 19, 137] (.both 164016583 .L))))))))))) (.W 23935487 [3, 5, 7] (.B
    23935487 (.W 47870973 [3, 5, 31] (.W 67108351 [3, 11] (.B 67108351 (.W 82018303 [3, 5, 163] (.B
    82018303 (window91 .L) (.W 164016583 [3, 7, 31] (.both 164016583 .L)))) (.W 82018303 [3, 5, 163]
    (.B 82018303 (.W 164036605 [3, 7] .L) (.W 164016583 [3, 7] (.both 164016583 .L))))))) (.W
    47870973 [3, 5, 19, 31, 233, 269, 499, 787, 229597] (.W 67108351 [3, 5, 11, 19, 97, 1201, 7669]
    (.B 67108351 (.W 82018303 [3, 5, 7, 163] (.B 82018303 (.W 164036605 [3, 5, 7, 11, 17, 31, 43,
    6761] .L) (.W 164016583 [3, 5, 7, 11, 17, 31, 43, 137, 6761] (.both 164016583 .L)))) (.W
    82018303 [3, 5, 7, 163] (.B 82018303 (.W 164036605 [3, 5, 7, 11, 17, 43, 6761] .L) (.W 164016583
    [3, 5, 7, 11, 17, 43, 137, 6761] (.both 164016583 .L)))))))))))))))))))))))))))))) (.W 1048447
    [3] (.B 1048447 (.W 1994623 [3, 5, 7, 11, 13, 71, 211, 241, 659] (.B 1994623 (.W 2096893 [] (.B
    2096893 (window30 (.W 4194271 [5] (.B 4194271 .U (window36 (.B 4811647 .U (.W 9623293 [3, 5, 11,
    47, 107, 1873] (.W 12581357 [3, 59] (.B 12581357 (.W 25162713 [3, 5, 7, 71] (.W 50325425 [3, 31]
    (.W 67108351 [5, 61] (.B 67108351 (window83 (.B 82018303 (window91 (.W 255311743 [5, 13] (.B
    255311743 (.W 307945471 [3] (.both 307945471 (window93 (.both 536866807 .L)))) (.W 307945471 [3]
    (.both 307945471 certificate61))))) (window91 (.W 255311743 [3, 5, 13] (.B 255311743 (.W
    307945471 [3] (.both 307945471 .L)) .L))))) (window83 (.B 82018303 (.W 164036605 [3, 7] (.W
    255311743 [5, 13] (.both 255311743 .L))) (.W 164036605 [3, 7] (.W 255311743 [3, 5, 13] (.both
    255311743 .L))))))))) (.W 14434943 [5, 11] (.B 14434943 (.W 28869885 [3, 5, 7, 71] (.W 57739769
    [3, 31] (.W 67108351 [5, 239] (.B 67108351 (window82 (.B 82018303 (window91 (.W 230959087 [5]
    (.B 230959087 (.W 255311743 [] (.both 255311743 (.W 461918173 [3, 13] (.both 461918173 .L))))
    (.W 255311743 [] (.B 255311743 (.W 510623485 [3, 13] .L) .L))))) (window91 (.W 230959087 [3]
    (.both 230959087 .L))))) (window82 (.B 82018303 (.W 164036605 [3, 7] (.W 230959087 [5] (.both
    230959087 .L))) (.W 164036605 [3, 7] (.W 230959087 [3] (.both 230959087 .L))))))))) (.W 15378431
    [] (.B 15378431 (.W 30756861 [3, 7, 71] (.W 61513721 [3, 31] (.W 61513723 [] (.B 61513723 (.W
    67108351 [5] (.B 67108351 (window89 (.W 255311743 [3, 7, 31] (.B 255311743 (.W 307945471 [3, 13]
    (.both 307945471 .L)) .L))) (window89 (.W 255311743 [3, 7] (.both 255311743 .L))))) (.W 67108351
    [5] (.B 67108351 (.W 134216701 [3, 163] (.W 255311743 [3, 5, 7, 31] (.both 255311743 .L))) (.W
    134216701 [3, 163] (.W 255311743 [3, 5, 7] (.both 255311743 .L))))))))) (.W 30756861 [3, 5, 7,
    19, 71, 233, 269] (.W 61513721 [3, 5, 13, 31, 97, 137, 499, 7669] (.W 67108351 [5, 11] (.B
    67108351 (window83 (.both 82018303 (.W 164036605 [3, 5, 7, 11, 17, 31, 37] .L))) (window83
    (.both 82018303 (.W 164036605 [3, 5, 7, 11, 17, 37] .L))))))))))))))))))) (window30 (.W 4194271
    [3] (.B 4194271 (window36 (.B 4811647 (.W 6290681 [11] (.B 6290681 (.W 12581361 [3, 7, 37, 47]
    (.W 25162721 [3, 5, 7] (.W 33554167 [3, 227] (.B 33554167 .U (window76 (window82 (.B 82018303
    (.W 164036605 [3, 5, 7, 367, 3701] (.W 255311743 [3, 5] (.B 255311743 (.W 510623485 [3, 71] (.W
    656146423 [5, 7, 233] (.B 656146423 (.W 1312292845 [3] (.W 2147483647 [5, 7, 31] (.both
    2147483647 (.W 4294967293 [3, 7] .L)))) (.W 1312292845 [3] (.W 2147483647 [3, 5, 7, 31]
    certificate57))))) (.W 510623485 [3, 71] (.W 656146423 [3, 5, 7, 233] (.B 656146423 (.W
    1312292845 [3, 5] (.W 2147483647 [3, 5, 31] certificate86)) (.W 1312292845 [3, 5] .L))))))) (.W
    164036605 [3, 5, 7, 367, 3701] (.W 255311743 [3] (.both 255311743 (.W 510623485 [3, 5, 71] (.W
    1021246969 [3, 5, 7, 233] .L)))))))))))) (.W 12581361 [3, 5, 7, 37, 47, 59] (.W 15378431 [11,
    19] (.B 15378431 (.W 30756861 [3, 7] (.W 33554167 [3, 29] (.B 33554167 certificate22 (window73
    (.B 61513723 (.W 123027445 [3, 5] (.W 246054889 [3, 5, 7, 367, 3701] .L)) (.W 123027445 [3, 5]
    .L)))))) (.W 28869881 [3, 5, 7, 19, 113] (.B 28869881 (.W 33554167 [3, 29] (.B 33554167
    (window76 (.W 82018303 [3, 17] (.both 82018303 (.W 164036605 [3, 5, 7, 179] .L)))) (window76
    (window82 (.both 82018303 (.W 164036605 [3, 5, 7, 179, 367] .L)))))) (.W 33554167 [3, 29, 499]
    (.B 33554167 (.W 67108333 [3, 5, 11, 31, 137, 7669] (.W 82018303 [3, 17] (.both 82018303 (.W
    164036605 [3, 5, 7, 23, 37, 3701, 17291] .L)))) (.W 67108333 [3, 5, 11, 31, 137, 2707, 7669]
    (window82 (.both 82018303 (.W 164036605 [3, 5, 7, 23, 37, 41, 367, 3701, 17291] .L)))))))))))))
    (.W 6290681 [11] (.B 6290681 (.W 12581361 [3, 7, 47] (.W 25162721 [3, 5, 7] (.W 33554167 [3,
    227] (.B 33554167 (window76 (.W 82018303 [3, 17, 163] (.both 82018303 .L))) (window76 .L)))))
    (.W 12581361 [3, 5, 7, 47, 59, 107] (.W 14434943 [11, 19] (.B 14434943 (.W 28869885 [3, 5, 7]
    (.W 33554167 [3, 29] (.both 33554167 (.W 67108333 [3, 5, 31, 239] .L)))) (.W 15378431 [] (.B
    15378431 (.W 30756861 [3, 7] (.W 33554167 [3, 29] (.both 33554167 certificate62))) (.W 30756861
    [3, 5, 7, 19, 113, 269] (.W 33554167 [3, 29, 499] (.B 33554167 (.W 67108333 [3, 5, 11, 31, 137,
    7669] .L) (.W 67108333 [3, 5, 11, 31, 137, 2707, 7669] .L))))))))))))) (window36 (.B 4811647 (.W
    6290681 [11] (.B 6290681 (.W 12581361 [3, 37, 47] (.W 25162721 [3, 5, 7, 71] (.W 50325441 [3, 5,
    31, 227] (window78 certificate87)))) (.W 12581361 [3, 5, 37, 47, 59, 1873] (.W 15378431 [5, 11,
    19] (.B 15378431 (.W 30756861 [3, 7, 71] (.W 61513721 [3, 5, 29, 31] .L)) (.W 28869881 [3, 5, 7,
    19, 71, 113, 233] (.B 28869881 (.W 57739761 [3, 29, 31] .L) (.W 57739761 [3, 5, 29, 31, 97, 137,
    499, 7669] .L)))))))) (.W 6290681 [11] (.B 6290681 (.W 12581361 [3, 47] (.W 25162721 [3, 5, 7,
    71] (.W 50325441 [3, 31, 227] .L))) (.W 12581361 [3, 5, 47, 59, 107, 1873] (.W 14434943 [5, 11,
    19] (.B 14434943 (.W 28869885 [3, 5, 7, 71] .L) (.W 15378431 [] (.B 15378431 (.W 30756861 [3, 7,
    71] .L) (.W 30756861 [3, 5, 7, 19, 71, 113, 233, 269] .L))))))))))))))) (.W 2096893 [] (.B
    2096893 (window30 (.W 4194271 [5] (.B 4194271 (window36 (.B 4811647 (.W 9623293 [3, 5, 7, 11,
    47, 1609] (.W 11967743 [3, 37] (.B 11967743 (.W 23935485 [3, 5, 7] (window63 (.B 33554167 (.W
    67108333 [3, 5, 31, 709] (.W 82018303 [3, 17] (.B 82018303 (.W 164036605 [3, 7, 3701] (.W
    328073209 [3, 5, 7, 13] .L)) (.W 164036605 [3, 7, 3701] .L)))) (.W 67108333 [3, 5, 31, 709]
    (window82 (.both 82018303 (.W 164036605 [3, 7, 367, 3701] .L))))))) (.W 12581357 [] (.B 12581357
    (.W 25162713 [3, 5] (window66 (.B 33554167 (.W 67108333 [3, 5, 31, 61] (.W 82018303 [3, 7, 17]
    (.both 82018303 (.W 164036605 [3, 5, 7, 3701] .L)))) (.W 67108333 [3, 5, 31, 61] (.W 82018303
    [3, 7] (.both 82018303 (.W 164036605 [3, 5, 7, 367, 3701] .L))))))) (.W 15378431 [11] (.B
    15378431 (.W 30756861 [3, 7] (window66 (.B 33554167 certificate22 (window73 (.both 61513723 (.W
    123027445 [3, 5] .L)))))) (.W 23935487 [3, 5, 7] (.B 23935487 (window63 (.B 33554167 (window76
    (.W 82018303 [3, 17] (.both 82018303 (.W 164036605 [3, 7, 3701] .L)))) (window76 (window82
    (.both 82018303 (.W 164036605 [3, 7, 367, 3701] .L)))))) (.W 28869881 [5, 19] (.B 28869881
    (window66 (.B 33554167 (window76 (.W 82018303 [3, 7, 17] (.both 82018303 (.W 164036605 [3, 5, 7,
    179] .L)))) (window76 (.W 82018303 [3, 7] (.B 82018303 (.W 164036605 [3, 5, 7, 179, 367] .L)
    .L))))) (.W 33554167 [3, 499, 229597] (.B 33554167 (.W 67108333 [3, 5, 11, 13, 31, 7669] (.W
    82018303 [3, 7, 17] (.both 82018303 (.W 164036605 [3, 5, 7, 17, 23, 43, 3701] .L)))) (.W
    67108333 [3, 5, 11, 13, 31, 2707, 7669] (.W 82018303 [3, 7] (.B 82018303 (.W 164036605 [3, 5, 7,
    17, 23, 41, 43, 367, 3701] .L) .L)))))))))))))))) (.W 9623293 [3, 5, 7, 11, 47, 107, 1609] (.W
    11967743 [3] (.B 11967743 (.W 23935485 [3, 5, 7] (window63 (.both 33554167 (.W 67108333 [3, 5,
    31, 709] .L)))) (.W 12581357 [] (.B 12581357 (.W 25162713 [3, 5, 7] (window66 (.both 33554167
    (.W 67108333 [3, 31, 61] .L)))) (.W 14434943 [11] (.B 14434943 (.W 28869885 [3, 5, 7] (window66
    (.both 33554167 (.W 67108333 [3, 5, 31, 239] .L)))) (.W 15378431 [] (.B 15378431 (.W 30756861
    [3, 7] (window66 (.both 33554167 certificate62))) (.W 23935487 [3, 5, 7] (.B 23935487 (window63
    (.both 33554167 (window76 .L))) (.W 33554167 [3, 5, 19, 269, 499, 229597] (.B 33554167 (.W
    67108333 [3, 5, 11, 13, 31, 7669] .L) (.W 67108333 [3, 5, 11, 13, 31, 2707, 7669]
    .L)))))))))))))))) (window36 (.B 4811647 (.W 9623293 [3, 5, 11, 47, 1609, 1873] (.W 11967743 [3,
    37] (.B 11967743 (.W 23935485 [3, 5, 7, 71] (.W 47870969 [3, 5, 31] .L)) (.W 12581357 [] (.B
    12581357 (.W 25162713 [3, 5, 71] (.W 50325425 [3, 5, 31, 229597] .L)) (.W 15378431 [5, 11] (.B
    15378431 (.W 30756861 [3, 7, 71] (.W 61513721 [3, 5, 31, 229597] .L)) (.W 23935487 [3, 5, 7, 71]
    (.B 23935487 (.W 47870973 [3, 5, 31] .L) (.W 28869881 [5, 19, 233] (.B 28869881 (.W 57739761 [3,
    31, 229597] .L) (.W 57739761 [3, 5, 13, 31, 97, 499, 7669, 229597] .L)))))))))))) (.W 9623293
    [3, 5, 11, 47, 107, 1609, 1873] (.W 11967743 [3] (.B 11967743 (.W 23935485 [3, 5, 7, 71] (.W
    47870969 [3, 31] .L)) (.W 12581357 [] (.B 12581357 (.W 25162713 [3, 5, 7, 71] .L) (.W 14434943
    [5, 11] (.B 14434943 (.W 28869885 [3, 5, 7, 71] .L) (.W 15378431 [] (.B 15378431 (.W 30756861
    [3, 7, 71] .L) (.W 23935487 [3, 5, 7, 71] (.B 23935487 .L (.W 47870973 [3, 5, 19, 31, 233, 269,
    499, 229597] .L))))))))))))))))) (window30 (.W 4194271 [3] (.B 4194271 (window36 (.B 4811647 (.W
    6290681 [11, 1609] (.B 6290681 (.W 12581361 [3, 5, 7, 37, 47] (.W 25162721 [3, 5] (.W 33554167
    [227, 229597] certificate88))) (.W 11967743 [3, 5, 7, 37, 47] (.B 11967743 (.W 23935485 [3, 5]
    .L) (.W 15378431 [11, 19] (.B 15378431 (.W 30756861 [3] .L) (.W 23935487 [3, 5] (.both 23935487
    .L)))))))) (.W 6290681 [11, 1609] (.B 6290681 (.W 12581361 [3, 5, 7, 47] (.W 25162721 [3, 5, 7]
    .L)) (.W 11967743 [3, 5, 7, 47, 107] (.B 11967743 (.W 23935485 [3, 5, 7] .L) (.W 14434943 [11,
    19] (.B 14434943 (.W 28869885 [3, 5] .L) (.W 15378431 [] (.B 15378431 (.W 30756861 [3, 7] .L)
    (.W 23935487 [3, 5, 7] (.both 23935487 .L)))))))))))) (window36 (.B 4811647 (.W 6290681 [11,
    1609] (.B 6290681 (.W 12581361 [3, 5, 37, 47] (.W 25162721 [3, 5, 71] .L)) (.W 11967743 [3, 5,
    37, 47, 1873] (.B 11967743 (.W 23935485 [3, 5, 71] .L) (.W 15378431 [5, 11, 19] (.B 15378431 (.W
    30756861 [3, 71] .L) (.W 23935487 [3, 5, 71] (.both 23935487 .L)))))))) (.W 6290681 [11, 1609]
    (.B 6290681 (.W 12581361 [3, 5, 47] (.W 25162721 [3, 5, 7, 71] .L)) (.W 11967743 [3, 5, 47, 107,
    1873] (.B 11967743 (.W 23935485 [3, 5, 7, 71] .L) (.W 14434943 [5, 11, 19] (.both 14434943
    .L))))))))))))))) (.W 1994623 [3, 5, 7, 11, 13, 23, 71, 211, 241, 659] (.B 1994623 (.W 3989245
    [3, 5, 7, 11, 13, 61] (.W 4194271 [5, 7] (.B 4194271 (window36 (.B 4811647 (.W 9623293 [3, 5, 7,
    11, 13, 47] (.W 15378431 [3, 5, 11, 37, 59] (.both 15378431 .L))) (.W 9623293 [3, 5, 7, 11, 13,
    47, 107] (.W 14434943 [3, 5, 11, 59] (.both 14434943 .L))))) (window36 (.B 4811647 (.W 9623293
    [3, 5, 11, 13, 47, 1873] (.W 15378431 [3, 5, 11, 37, 59] (.both 15378431 .L))) (.W 9623293 [3,
    5, 11, 13, 47, 107, 1873] (.W 14434943 [3, 5, 11, 59] (.both 14434943 .L)))))))) (.W 3989245 [3,
    5, 7, 11, 13, 61] (.W 4194271 [3, 7] (.B 4194271 (window36 (.B 4811647 (.W 9623293 [3, 5, 7, 11,
    13, 47, 1609] (.W 11967743 [3, 37] (.both 11967743 .L))) (.W 9623293 [3, 5, 7, 11, 13, 47, 107,
    1609] .L))) (window36 (.B 4811647 (.W 9623293 [3, 5, 11, 13, 47, 1609, 1873] .L) (.W 9623293 [3,
    5, 11, 13, 47, 107, 1609, 1873] .L))))))))))))))) (.W 262111 [3] (.B 262111 (.W 524221 [3, 5, 7]
    (.B 524221 (window3 (.B 524287 (.W 1048573 [3, 17] (.B 1048573 (window13 (.B 1994623 (window29
    (.W 4811647 [3, 5, 41] (.B 4811647 (.W 6291437 [11, 29] (.B 6291437 (.W 12582873 [3, 37, 47] (.W
    25165745 [3, 5, 7, 1447] (.W 50331489 [3, 5, 19, 31] (.W 82018303 [3, 5, 29] (.both 82018303
    .L))))) (.W 12582873 [3, 5, 7, 37, 47, 59] (.W 15378431 [5, 11] (.B 15378431 (.W 30756861 [3, 7,
    1447] (.W 61513721 [3, 5, 31] .L)) (.W 28869881 [3, 5, 7, 13, 19, 31, 1447] (.B 28869881 (.W
    57739761 [3, 5, 31] .L) (.W 57739761 [3, 5, 31, 53, 137, 499, 7669] .L)))))))) (.W 6291437 [11,
    29] (.B 6291437 (.W 12582873 [3, 47] (.W 25165745 [3, 5, 7, 1447] (.W 50331489 [3, 19, 31] .L)))
    (.W 12582873 [3, 5, 7, 47, 59, 107] (.W 14434943 [5, 11] (.B 14434943 (.W 28869885 [3, 5, 7,
    1447] .L) (.W 15378431 [] (.B 15378431 (.W 30756861 [3, 7, 1447] .L) (.W 30756861 [3, 5, 7, 13,
    19, 31, 269, 1447] .L))))))))))) (window29 (.W 4811647 [3, 41] (.B 4811647 (.W 6291437 [11, 29,
    1609] (.B 6291437 (.W 12582873 [3, 5, 37, 47] (.W 25165745 [3, 5, 1447] .L)) (.W 11967743 [3, 5,
    7, 37, 47] (.B 11967743 (.W 23935485 [3, 5, 1447] .L) (.W 15378431 [5, 7, 11] (.B 15378431 (.W
    30756861 [3, 1447] .L) (.W 23935487 [3, 5, 1447] (.both 23935487 .L)))))))) (.W 6291437 [11, 29,
    1609] (.B 6291437 (.W 12582873 [3, 5, 47] (.W 25165745 [3, 5, 7, 1447] .L)) (.W 11967743 [3, 5,
    7, 47, 107] (.B 11967743 (.W 23935485 [3, 5, 7, 1447] .L) (.W 14434943 [5, 7, 11] (.both
    14434943 .L))))))))))) (window13 (.B 1994623 (.W 3145721 [3, 5, 7] (.B 3145721 (.W 4811647 [3,
    5, 41] (.B 4811647 (.W 9623293 [3, 11, 47] (.W 19246585 [3, 7, 19, 37, 1447] .L)) (.W 9623293
    [3, 11, 47] (.W 19246585 [3, 7, 19, 1447] .L)))) (.W 4811647 [3, 5, 13, 41] (.B 4811647 (.W
    9623293 [3, 5, 11, 23, 29, 47] (.W 15378431 [3, 7, 11, 37, 47, 59] (.both 15378431 .L))) (.W
    9623293 [3, 5, 11, 23, 29, 47, 107] (.W 14434943 [3, 7, 11, 47, 59] (.both 14434943 .L)))))))
    (.W 3145721 [3, 5, 7] (.B 3145721 (.W 4811647 [3, 41] (.both 4811647 (.W 9623293 [3, 5, 11, 47]
    .L))) (.W 4811647 [3, 5, 13, 41] (.B 4811647 (.W 9623293 [3, 5, 11, 23, 29, 47, 1609] .L) (.W
    9623293 [3, 5, 11, 23, 29, 47, 107, 1609] .L))))))))) (.W 1048573 [3, 17] (window13 (.B 1994623
    (window29 (.W 4811647 [3, 5, 41] (.both 4811647 .L))) (window29 .L)))))) (window3 (.B 524287 (.W
    1048573 [3] (.B 1048573 (window13 (.B 1994623 (window29 (window37 (.B 4811647 (.W 6291437 [11,
    17] (.B 6291437 (.W 12582873 [3, 37, 47, 137] .L) (.W 12582873 [3, 5, 7, 11, 37, 47, 59, 137]
    .L))) (.W 6291437 [11, 17] (.B 6291437 .L (.W 12582873 [3, 5, 7, 11, 47, 59, 107, 137] .L))))))
    (window29 (window36 (.both 4811647 (.W 6291437 [11, 17, 1609] (.both 6291437 .L))))))) (window13
    (.B 1994623 (.W 3145721 [3, 7, 13] (.B 3145721 (window37 (.both 4811647 .L)) (.W 4811647 [3, 5,
    13] (.B 4811647 (.W 9623293 [3, 5, 11, 17, 23, 47, 137] .L) .L)))) (.W 3145721 [3, 5, 7, 13] (.B
    3145721 (window36 (.both 4811647 .L)) (.W 4811647 [3, 5, 13] (.both 4811647 .L)))))))) (.W
    1048573 [3] (window13 (.both 1994623 (window29 .L)))))))) (.W 524221 [3, 5, 7] (window4 (.B
    524287 (.W 1048447 [3] (.B 1048447 (.W 1048573 [] (.B 1048573 (window13 (.both 1994623 (.W
    2096893 [] (.both 2096893 (.W 4193785 [3, 5, 7, 13] .L))))) (window13 (.B 1994623 (.W 2096893 []
    (.both 2096893 (.W 3145721 [3, 7] (.both 3145721 .L)))) (.W 2096893 [] (.both 2096893 (.W
    3145721 [3, 5, 7] (.both 3145721 .L)))))))) (.W 1048573 [] (.B 1048573 (window12 (.both 1994623
    (.W 3989245 [3, 5, 7, 13, 61] .L))) (window12 (.B 1994623 (.W 3145721 [3, 7, 61] (.both 3145721
    .L)) (.W 3145721 [3, 5, 7, 61] (.both 3145721 .L)))))))) (.W 1048447 [3] (.B 1048447 (window13
    (.both 1994623 .L)) (window12 (.both 1994623 .L))))))))))))) (.W 75181 [3, 7] (window1 (.B
    131071 (.W 185221 [3, 7] (.B 185221 (.W 262111 [3, 5] (.B 262111 (.W 370441 [3, 11] (.B 370441
    (window2 (.B 524221 (window4 (.B 524287 certificate6 (.W 1048573 [3, 13, 17, 179]
    certificate63))) (window4 (.B 524287 certificate6 (.W 1048573 [3, 13, 17, 179] .L))))) (window2
    (.B 524221 (window4 (.B 524287 (window7 (.both 1048573 certificate63)) (window7 .L))) (window4
    (.both 524287 (window7 .L))))))) (.W 370441 [3, 11] (.B 370441 (.W 524287 [3, 5] (.both 524287
    (.W 1048447 [3, 17, 179] (.both 1048447 .L)))) (.W 524287 [3, 5] (.both 524287
    certificate64)))))) (.W 262111 [3, 5] (.B 262111 (.W 524221 [3, 5, 7, 11, 47] (.both 524221
    (window4 (.both 524287 (.W 1048573 [3, 7, 13, 17] .L))))) (.W 524221 [3, 5, 7, 11, 47] (window4
    (.both 524287 (.W 1048447 [3, 7, 11, 13, 17] (.both 1048447 .L))))))))) (.W 185221 [3, 7] (.B
    185221 (.W 262111 [3, 5] (.B 262111 (.W 370441 [3] (.B 370441 (window2 (.both 524221 (window3
    (.both 524287 (.W 1048573 [3, 17, 179] .L))))) (window2 (.B 524221 (window3 (.both 524287 (.W
    1048573 [3, 17] .L))) .L)))) (.W 370441 [3] (.B 370441 (.W 524287 [3, 5] (.B 524287 (.W 1048447
    [3, 17, 179] (.both 1048447 .L)) .L)) (.W 524287 [3, 5] (.B 524287 certificate64 .L)))))) (.W
    262111 [3, 5] (.both 262111 (.W 524221 [3, 5, 7, 47] .L))))))))))))))
    [15583, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [9397, 73, 5] 15583 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk4 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [16381, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [15583, 9397, 73, 5] 16381) : False := by
  exact sound C
    (.W 20023 [3, 19] (.B 20023 .U (.W 36037 [3, 7, 181] (.B 36037 (.W 72073 [3, 7] (.B 72073 .U
    (window1 (.B 131071 (.W 262141 [3, 5] (.W 524281 [3, 5, 7, 11, 19] (window4 (.B 524287 (.W
    1048573 [3, 7, 13, 17] (.B 1048573 (window9 (.B 1153183 (window17 (.W 4194271 [3, 5, 11, 13,
    113, 347, 1681] (.B 4194271 (.W 6291437 [3, 11, 29, 73] (.B 6291437 .U (.W 7629143 [5, 19] (.B
    7629143 .U (.W 10172191 [3, 5, 7, 13, 47] (.B 10172191 .U (.W 12482321 [3] (.B 12482321 (.W
    24964641 [3, 5] (window63 (.B 33554167 .U (.W 67108333 [3, 5, 19, 31] (window82 (.B 82018303
    (window90 (.W 328073209 [3, 5] (window95 (.W 656146423 [] (.B 656146423 (.W 1312292845 [3, 11]
    (.W 2147477503 [3, 5, 31] (.B 2147477503 (window102 (.B 2147483647 (window119 (.W 8589934585 [3,
    43, 1613, 9241] (.W 17179869169 [3, 5, 7, 29, 59] .L))) (window119 (.W 8589934585 [3, 43, 1613]
    .L)))) (window102 (.B 2147483647 (window119 (.W 8589934585 [3, 5, 43, 1613, 9241] (.W
    17179869169 [3, 5, 7, 59] .L))) (window119 (.W 8589934585 [3, 5, 43, 1613] .L))))))) (.W
    1312292845 [3, 11] (.W 2147477503 [3, 31] (.B 2147477503 (window102 (.B 2147483647 (window119
    (.W 8589934585 [3, 43, 9241] .L)) (window119 .L))) (window102 (.B 2147483647 (window119 (.W
    8589934585 [3, 5, 43, 9241] .L)) (window119 .L))))))))))) (window90 (.W 328073209 [3, 5]
    (window95 (.W 1312292833 [3, 11] .L)))))))))) (.W 15378431 [5, 11, 13, 23] (.B 15378431 (.W
    30756861 [3, 5, 113] (.W 33548287 [3] (.B 33548287 (.W 33554167 [] (.B 33554167 .U (window73 (.B
    61513723 .U (.W 123027445 [3, 5, 397] (.W 246054889 [3, 7, 13, 283, 367] (.W 492109777 [3, 5, 7,
    131, 167] (.W 984219553 [3, 5, 7, 233] (.W 1968439105 [3, 5, 7, 89, 727, 1483] (.W 2147477503
    [3, 31] (.B 2147477503 (window102 (.B 2147483647 (.W 4261412863 [3, 5, 241] (.B 4261412863 (.W
    8522825725 [3, 5, 9241] (window128 (.W 34091302897 [3, 5, 23, 29] (.W 68182605793 [3, 5, 7, 13,
    31] (.W 136365211585 [3, 5, 17] (.W 137437872127 [3, 5] (.both 137437872127 (.W 274875744253 [3,
    5, 163, 223, 677] .L)))))))) (.W 8522825725 [3, 5, 11, 31, 3079, 9241] (.W 17045651449 [3, 5, 7,
    43, 131, 1823] (.W 34091302897 [3, 5, 11, 23, 29, 199] (.W 68182605793 [3, 5, 7, 13, 31]
    .L)))))) (.W 4261412863 [3, 5, 241] (.B 4261412863 (.W 8522825725 [3, 5] (window128 (.W
    34091302897 [3, 23, 29] .L))) (.W 8522825725 [3, 5, 11, 31, 3079] (.W 17045651449 [3, 5, 7, 43,
    131, 1823] (.W 34091302897 [3, 5, 11, 23, 29, 199] .L))))))) (window102 (.B 2147483647
    (window108 (.B 4261412863 (.W 8522825725 [3, 5, 9241] (window128 (.W 34091302897 [3, 5, 23]
    .L))) (.W 8522825725 [3, 5, 11, 31, 3079, 9241] (.W 17045651449 [3, 5, 7, 17, 43, 131, 1823] (.W
    34091302897 [3, 5, 11, 23, 199] .L))))) (window108 (.B 4261412863 (.W 8522825725 [3, 5]
    (window128 .L)) (.W 8522825725 [3, 5, 11, 31, 3079] (.W 17045651449 [3, 5, 7, 17, 43, 131, 1823]
    .L))))))))))))))))) (.W 33554167 [] (.B 33554167 (window73 (.B 61513723 .U (.W 66572383 [] (.B
    66572383 .U (.W 133144765 [3, 5, 17] (.W 266289529 [3, 5, 7, 13, 283, 1381] (.W 532579057 [3, 5,
    7, 131, 167] (.W 1065158113 [3, 5, 7, 89, 233] (.W 1073733343 [3, 5, 7] (.B 1073733343 (.W
    2147466685 [3, 727, 7247] (.W 2147477503 [5] (.B 2147477503 .U (window102 (.B 2147483647 .U
    (window108 (.B 4261412863 (.W 8522825725 [3] (.W 17045651449 [5, 7, 11, 17, 1823] (.W
    34091302897 [3] (.W 68182605793 [5, 7, 13, 31] (.W 136365211585 [3] (.W 272730423169 [5, 7, 11,
    19, 163, 223] .L)))))) (.W 8522825725 [3, 11, 31] (.W 17042530303 [3, 5, 7, 11, 17, 1823] (.B
    17042530303 (.W 34085060605 [3] (.W 68170121209 [5, 7, 13, 31] .L)) (.W 34085060605 [3, 5, 17,
    23, 199] (.W 68170121209 [3, 5, 7, 13, 31] .L)))))))))))) (.W 2147466685 [3, 727, 7247]
    (window101 (.B 2147477503 (window102 (.B 2147483647 (.W 4261412863 [3, 5, 241] (.B 4261412863
    (.W 8522825725 [3, 5, 9241] (window127 (.W 34091302897 [3, 5, 17, 29] (.W 68182605793 [3, 5, 7,
    13, 31] (.W 136365211585 [3, 5, 17] (.W 272730423169 [3, 5, 11, 19, 163, 223] .L)))))) (.W
    8522758417 [3, 5, 11, 31, 9241] (.B 8522758417 (.W 17045516833 [3, 5, 7, 11, 1823] (.W
    34091033665 [3, 5, 29, 41] (.W 68182067329 [3, 5, 7, 13, 31] (.W 136364134657 [3, 5, 17] .L))))
    (window126 (.B 17042530303 (.W 34085060605 [3, 5, 17, 29] (.W 68170121209 [3, 5, 13, 31] .L))
    (.W 34085060605 [3, 5, 17, 23, 29, 199] (.W 68170121209 [3, 5, 7, 13, 31, 74887] .L)))))))) (.W
    4261412863 [3, 5, 241] (.B 4261412863 (.W 8522825725 [3, 5] (window127 (.W 34091302897 [3, 17,
    29] .L))) (.W 8522758417 [3, 5, 11, 31] (.B 8522758417 (.W 17045516833 [3, 5, 7, 11, 1823] (.W
    34091033665 [3, 29, 41] .L)) (window126 (.B 17042530303 (.W 34085060605 [3, 17, 29] .L) (.W
    34085060605 [3, 5, 17, 23, 29, 199] .L))))))))) (window102 (.B 2147483647 (window108 (.B
    4261412863 (.W 8522825725 [3, 5, 9241] (window127 (.W 34091302897 [3, 5, 17] .L))) (.W
    8522758417 [3, 5, 11, 31, 9241] (.B 8522758417 (.W 17045516833 [3, 5, 7, 11, 1823] (.W
    34091033665 [3, 5, 41] .L)) (window126 (.B 17042530303 (.W 34085060605 [3, 5, 17] .L) (.W
    34085060605 [3, 5, 17, 23, 199] .L))))))) (window108 (.B 4261412863 (.W 8522825725 [3, 5]
    (window127 .L)) (.W 8522758417 [3, 5, 11, 31] (.B 8522758417 (.W 17045516833 [5, 7, 11, 1823]
    .L) (window126 (.both 17042530303 .L))))))))))))))))))))) (window73 (.B 61513723 (.W 66572383 []
    (.B 66572383 .U (.W 133144765 [3, 5] (.W 266289529 [3, 7, 13, 283, 367, 1381] (.W 532579057 [3,
    5, 7, 11, 131, 167] (.W 1065158113 [3, 5, 7, 233] (.W 2130316225 [3, 5, 7, 727] .L))))))) (.W
    66572383 [] (.B 66572383 (.W 133144765 [3] (.W 266289529 [5, 7, 13, 283, 367] (.W 532579057 [3]
    (.W 1065158113 [5, 7, 19, 89, 233] .L)))) (.W 133144765 [3, 5] (.W 266289529 [3, 5, 7, 13, 283,
    367, 1381] (.W 532579057 [3, 5, 7, 131, 167] .L)))))))))))) (.W 30756861 [3, 5, 11, 13, 17, 19,
    113] (.W 33548287 [3, 499] (.B 33548287 (.W 33554167 [] (.B 33554167 (window71 (.B 49938431 (.W
    82018303 [3, 17, 397] (.B 82018303 (.W 164036605 [3, 7, 13, 283] (.W 328073209 [3, 5, 13] (.W
    656146417 [3, 5, 233] (.W 656146423 [] (.B 656146423 (.W 1073733343 [5, 1483] (.B 1073733343 (.W
    2147466685 [3, 5] (.W 2147477503 [5] (.B 2147477503 (window102 (.B 2147483647 (window118 (.W
    8589934585 [3, 17, 1613, 9241] (.W 17179869169 [3, 5, 7, 23, 29] (.W 34359738337 [3, 5] .L))))
    (window118 (.W 8589934585 [3, 17, 1613] (.W 17179869169 [3, 5, 7, 23, 29] .L))))) (window102 (.B
    2147483647 (window118 (.W 8589934585 [3, 5, 17, 1613, 9241] (.W 17179869169 [3, 5, 7, 23] .L)))
    (window118 (.W 8589934585 [3, 5, 17, 1613] (.W 17179869169 [3, 5, 7, 23] .L)))))))) (.W
    2147466685 [3, 5] (window101 (.B 2147477503 (window102 (.B 2147483647 (window118 (.W 8589934585
    [3, 1613, 9241] (.W 17179869169 [3, 5, 7, 17, 23, 29] .L))) (window118 (.W 8589934585 [3, 1613]
    .L)))) (window102 (.B 2147483647 (window118 (.W 8589934585 [3, 5, 1613, 9241] .L)) (window118
    (.W 8589934585 [3, 5, 1613] .L))))))))) (.W 1073733343 [5, 1483] (.B 1073733343 (.W 2147466685
    [3] (.W 2147477503 [5] (.B 2147477503 (window102 (.B 2147483647 (window118 (.W 8589934585 [3,
    17, 9241] .L)) (window118 (.W 8589934585 [3, 17] .L)))) (window102 (.B 2147483647 (window118 (.W
    8589934585 [3, 5, 17, 9241] .L)) (window118 (.W 8589934585 [3, 5, 17] .L))))))) (.W 2147466685
    [3] (window101 (.B 2147477503 (window102 (.B 2147483647 (.W 4294967293 [5, 53, 241] (.W
    8589934585 [3, 9241] .L)) (.W 4294967293 [5, 53, 241] .L))) (window102 (.B 2147483647 (window118
    (window125 .L)) (window118 .L))))))))))))) (.W 164036605 [3, 7, 13, 283] (.W 328073209 [3, 5,
    13] (.W 656146417 [3, 5, 233] (.W 1073733343 [3, 5, 1483] (.both 1073733343 .L))))))) (.W
    82018303 [3, 5, 11, 17, 53, 83, 397, 3343, 7669] (.B 82018303 (.W 164036605 [3, 5, 7, 13, 19,
    283] (.W 201325001 [5, 23, 109] (.B 201325001 (.W 402650001 [3, 5, 7, 131, 167] (.W 656146423
    [3, 5, 233] (.both 656146423 certificate29))) (.W 402650001 [3, 5, 7, 131, 167, 1223] (.W
    442822271 [7, 967, 3149] (.B 442822271 (.W 656146423 [3, 5, 233] (.both 656146423 (.W 1073733343
    [3, 5, 7, 1483] (.both 1073733343 .L)))) (.W 656146423 [3, 5, 23, 233] (.both 656146423 (.W
    799014911 [5] (.both 799014911 .L)))))))))) (.W 164036605 [3, 5, 7, 13, 19, 283, 2243, 3539] (.W
    201325001 [3, 23, 109] (.B 201325001 (.W 402650001 [3, 5, 7, 131, 167] (.W 805300001 [3, 5, 17,
    233] .L)) (.W 402650001 [3, 5, 7, 83, 97, 131, 167, 1223] (.W 442822271 [7, 967, 3149] (.B
    442822271 (.W 885644541 [3, 5, 17, 233] .L) (.W 799014911 [3, 5, 17, 19, 233] (.both 799014911
    .L)))))))))))) (window71 (.B 49938431 (.W 82018303 [3, 397] (.both 82018303 certificate65)) (.W
    82018303 [3, 5, 11, 53, 83, 397, 2707, 3343, 7669] (.B 82018303 (.W 164036605 [3, 5, 7, 13, 19,
    41, 283, 367] (.W 328073209 [3, 5, 7, 13, 23, 109, 131, 167, 1223] (.W 442822271 [3, 5, 7, 967,
    3149] (.both 442822271 .L)))) (.W 164036605 [3, 5, 7, 13, 19, 41, 283, 367, 2243, 3539] (.W
    328073209 [3, 5, 7, 13, 23, 83, 97, 109, 131, 167, 1223] .L)))))))) (.W 33554167 [] (.B 33554167
    (.W 49929287 [3, 5, 7, 31] (.B 49929287 (.W 82018303 [3, 17] (.B 82018303 (.W 164036605 [3, 7,
    13, 283] (.W 328073209 [3, 5, 7] (.W 656146417 [3, 5, 233] .L))) (.W 164036605 [3, 7, 13, 283]
    (.W 328073209 [3, 5, 7] .L)))) (window70 (.B 49938431 (.W 82018303 [3, 5, 17] (.B 82018303 (.W
    164036605 [3, 7, 13, 283, 1381] (.W 328073209 [3, 5, 13] (window95 .L))) (.W 164036605 [3, 7,
    13, 283, 1381] (.W 328073209 [3, 5, 13, 23] (window95 .L))))) (.W 66572383 [11, 17, 53, 83,
    3343, 7669] (.B 66572383 (.W 82018303 [3, 17] (.B 82018303 (.W 164036605 [3, 5, 7, 13, 19, 283]
    (.W 201325001 [5] (.B 201325001 (.W 402650001 [3] (.W 656146423 [3, 5, 19, 233] (.both 656146423
    .L))) (.W 399434297 [3, 5, 1223] (.B 399434297 .L (.W 442822271 [7, 967, 3149] (.both 442822271
    .L))))))) (.W 164036605 [3, 5, 7, 13, 19, 283] (.W 201325001 [3] (.B 201325001 (.W 402650001 [3,
    5] .L) (.W 399434297 [3, 5, 83, 1223] (.both 399434297 .L))))))) (.W 82018303 [3, 5, 17] (.B
    82018303 (.W 164036605 [3, 5, 7, 11, 13, 19, 283, 1381] (.W 201325001 [5, 19, 31, 109] (.B
    201325001 (.W 402650001 [3, 5, 7, 131, 167] .L) (.W 402650001 [3, 5, 7, 131, 167, 1223, 22699]
    .L)))) (.W 164036605 [3, 5, 7, 11, 13, 19, 283, 1381, 2243, 3539] (.W 201325001 [3, 19, 31, 109]
    (.B 201325001 (.W 402650001 [3, 5, 7, 23, 131, 167] .L) (.W 402650001 [3, 5, 7, 23, 83, 97, 131,
    167, 197, 1223, 22699] .L)))))))))))) (.W 49929287 [3, 5, 7, 31] (.B 49929287 (window82 (.B
    82018303 (window90 (.W 328073209 [3, 5, 7] .L)) (window90 (.W 328073209 [3, 7] .L)))) (window70
    (.B 49938431 (.W 82018303 [3, 5] (.B 82018303 (.W 164036605 [3, 7, 13, 283, 367, 1381] (.W
    328073209 [3, 5, 13] .L)) (.W 164036605 [3, 7, 13, 283, 367, 1381] (.W 328073209 [3, 13, 23]
    .L)))) (.W 66572383 [11, 17, 53, 83, 2707, 3343, 7669] (.B 66572383 (window82 (.B 82018303 (.W
    164036605 [5, 7, 13, 19, 41, 283, 367] (.W 328073209 [3, 5, 13, 1223] .L)) (.W 164036605 [5, 7,
    13, 19, 41, 283, 367] (.W 328073209 [3, 5, 13, 83, 1223] .L)))) (.W 82018303 [3, 5] (.B 82018303
    (.W 164036605 [3, 5, 7, 11, 13, 19, 41, 283, 367, 1381] (.W 328073209 [3, 5, 7, 13, 19, 31, 109,
    131, 167, 1223] .L)) (.W 164036605 [3, 5, 7, 11, 13, 19, 41, 283, 367, 1381, 2243, 3539] (.W
    328073209 [3, 5, 7, 13, 19, 23, 31, 83, 97, 109, 131, 167, 197, 1223]
    .L))))))))))))))))))))))))) (.W 6291437 [3, 11, 29, 73, 1873] (.B 6291437 (.W 10172191 [3, 7,
    13, 47] (.B 10172191 (.W 20344381 [3, 71] (.W 33548287 [19, 151] (.B 33548287 (.W 67096573 [3,
    5, 31] (.W 67108351 [397] (.B 67108351 (.W 134216701 [3, 7, 11] (.W 268433401 [3, 5, 7, 31, 283]
    (.W 402651967 [3, 41] (.both 402651967 certificate61)))) (.W 134216701 [3, 7, 11] (.W 268433401
    [3, 5, 7, 283] (.W 402651967 [3, 11, 41] (.both 402651967 .L))))))) (.W 67096573 [3, 5, 31]
    (window77 (.B 67108351 (.W 134216701 [3, 7, 11, 1381] (.W 268433401 [3, 7, 31, 283] .L)) (.W
    134216701 [3, 7, 11, 1381] (.W 268433401 [3, 7, 283] .L)))))))) (.W 20344381 [3, 5, 71, 113] (.W
    33292033 [3, 5, 19] (.B 33292033 (.W 33548287 [] (.B 33548287 (.W 67096573 [3, 5, 31] (.W
    82018303 [3, 397] (.both 82018303 (.W 164036605 [3, 7, 11, 283] .L)))) (.W 67096573 [3, 5, 31]
    (.W 82018303 [3, 5] (.both 82018303 (.W 164036605 [3, 7, 11, 283, 1381] .L)))))) (.W 33548287
    [3] (.B 33548287 (.W 67096573 [3, 5, 7, 31] (.W 67108351 [397] (.B 67108351 (window82 (.B
    82018303 (.W 164036605 [3, 7, 11, 31, 283] .L) (.W 164036605 [3, 7, 11, 31, 283, 3539] .L)))
    (window82 (.B 82018303 (.W 164036605 [3, 5, 7, 11, 283] .L) (.W 164036605 [3, 5, 7, 11, 283,
    3539] .L)))))) (.W 66572383 [3, 5, 7, 31] (.B 66572383 (.W 67108351 [] (.B 67108351 (window82
    (.both 82018303 (.W 164036605 [5, 7, 11, 31, 283] .L))) (window82 (.both 82018303 (.W 164036605
    [3, 5, 7, 11, 283] .L))))) (window78 (.B 67108351 (.W 82018303 [3, 5] (.B 82018303 (.W 164036605
    [3, 7, 11, 31, 283, 1381] .L) (.W 164036605 [3, 7, 11, 31, 283, 1381, 3539] .L))) (.W 82018303
    [3, 5] (.B 82018303 (.W 164036605 [3, 5, 7, 11, 283, 1381] .L) (.W 164036605 [3, 5, 7, 11, 283,
    1381, 3539] .L)))))))))))))) (.W 7629143 [5, 19] (.B 7629143 (.W 15258285 [3, 7, 13, 47] (.W
    30516569 [3, 71] (.W 30516571 [] (.B 30516571 (.W 33548287 [] (.B 33548287 (.W 67096573 [3, 5,
    13, 31] (.W 67108351 [397] (.both 67108351 (.W 134216701 [3] .L)))) (.W 67096573 [3, 5, 13, 31]
    (window77 (.both 67108351 (.W 134216701 [3, 1381] .L)))))) (.W 33548287 [] (.B 33548287 (.W
    67096573 [3, 5, 31] (.W 67108351 [397] (.both 67108351 (.W 134216701 [3, 7] .L)))) (.W 67096573
    [3, 5, 31] (window77 (.both 67108351 (.W 134216701 [3, 7, 1381] .L)))))))))) (.W 10172191 [3, 5,
    7, 13, 47] (.B 10172191 (.W 20344381 [3, 5, 11, 13, 71] (.W 33548287 [5, 13, 17, 19, 151, 233]
    (.B 33548287 (.W 67096573 [3, 5, 31, 53, 83, 97, 7669] (.W 67108351 [397] (.both 67108351 (.W
    122066291 [3, 5, 7, 19] (.both 122066291 .L))))) (.W 67096573 [3, 5, 17, 31, 53, 83, 97, 7669]
    (window77 (.both 67108351 (.W 122066291 [3, 5, 7, 11, 19] (.both 122066291 .L)))))))) (.W
    12482321 [3] (.B 12482321 (.W 24964641 [3, 5, 71] (.W 49929281 [3, 5, 31] (.W 67108351 [19]
    certificate87))) (.W 15378431 [5, 11, 13, 23] (.B 15378431 (.W 30756861 [3, 5, 71, 113] (.W
    33292033 [3] (.B 33292033 (.W 33548287 [] (.B 33548287 (window73 (.both 61513723 (.W 123027445
    [3, 5, 397] .L))) (window73 (.B 61513723 (.W 123027445 [3, 5] .L) .L)))) (.W 33548287 [3] (.B
    33548287 (.W 61513723 [3, 5, 31] (.B 61513723 (.W 67108351 [3, 5, 397] (.both 67108351 (window85
    .L))) (.W 67108351 [3, 5, 397] (.B 67108351 (.W 134216701 [3] .L) .L)))) (.W 61513723 [3, 5, 31]
    (.B 61513723 (.W 66572383 [] (.both 66572383 .L)) .L))))))) (.W 30756861 [3, 5, 11, 13, 17, 19,
    71, 113, 233] (.W 33292033 [3, 499] (.B 33292033 (.W 33548287 [] (.B 33548287 (.W 67096573 [3,
    5, 11, 31, 53, 83, 7669] .L) (.W 67096573 [3, 5, 11, 17, 31, 53, 83, 7669] .L))) (.W 33548287
    [3] (.B 33548287 (window71 (.B 49938431 (.W 67108351 [397] certificate87) (.W 67108351 [3, 5,
    11, 53, 83, 97, 397, 3343, 7669] certificate87))) (.W 49929287 [3, 5, 7, 31] (.B 49929287 .L
    (window70 (.B 49938431 (window77 certificate87) (.W 66572383 [11, 17, 53, 83, 97, 3343, 7669]
    (.both 66572383 .L)))))))))))))))))))))))) (window17 (.W 4194271 [3, 5, 11, 13, 17, 113, 347,
    1681] (.B 4194271 (.W 6291437 [3, 5, 11, 29, 73] (.B 6291437 (.W 10172191 [3, 7, 11, 47] (.B
    10172191 (.W 20344381 [3, 7] .L) (.W 20344381 [3, 5, 7, 113] .L))) (.W 7629143 [5, 113] (.B
    7629143 (.W 15258285 [3, 7, 47] (.W 30516569 [3, 7] .L)) (.W 10172191 [3, 5, 7, 11, 47] (.B
    10172191 (.W 13838207 [5, 11, 13] (.B 13838207 (.W 27676413 [3, 151] .L) (.W 27676413 [3, 5, 7,
    13, 19, 151] .L))) (.W 12482321 [3] (.B 12482321 (.W 24964641 [3, 5, 7] .L) (.W 13838207 [5, 11,
    13, 23] (.B 13838207 (.W 27676413 [3, 5, 113] .L) (.W 15378431 [11] (.B 15378431 (.W 30756861
    [3, 5, 7, 113] .L) (.W 30756861 [3, 5, 7, 11, 13, 19, 59, 113] .L))))))))))))) (.W 6291437 [3,
    5, 11, 29, 73, 1873] (.B 6291437 (.W 10172191 [3, 7, 11, 47] (.B 10172191 (.W 20344381 [3, 7,
    71] .L) (.W 20344381 [3, 5, 7, 71, 113] .L))) (.W 7629143 [5, 113] (.B 7629143 (.W 15258285 [3,
    7, 47] .L) (.W 10172191 [3, 5, 7, 11, 47] (.B 10172191 (.W 13838207 [5, 11, 13] (.B 13838207 .L
    (.W 27676413 [3, 5, 7, 13, 19, 71, 151, 233] .L))) (.W 12482321 [3] (.B 12482321 (.W 24964641
    [3, 5, 7, 71] .L) (.W 13838207 [5, 11, 13, 23] (.B 13838207 (.W 27676413 [3, 5, 71, 113] .L) (.W
    15378431 [11] (.both 15378431 .L))))))))))))))))) (window9 (.B 1153183 (window17 (.W 3145721 [3,
    5, 11, 13, 1681] (.B 3145721 (.W 4194271 [3, 5, 113] (.B 4194271 (.W 8388541 [3, 7, 11] (.W
    10172191 [7, 13, 47] (.B 10172191 (.W 20344381 [3, 19] (.W 33548287 [3, 151] (.both 33548287
    .L))) (.W 20344381 [3, 5, 19, 113] (.W 33548287 [3, 5] (.both 33548287 .L)))))) (.W 8388541 [3,
    7, 11] (.W 10172191 [3, 13, 47] (.B 10172191 (.W 20344381 [3, 19, 71] .L) (.W 20344381 [3, 5,
    19, 71, 113] .L)))))) (.W 4194271 [3, 5, 13, 113, 347] (.B 4194271 (.W 7629143 [3, 5, 11, 19,
    23, 29, 73] (.B 7629143 (.W 15258285 [3, 7, 13, 47] .L) (.W 10172191 [3, 5, 7, 13, 47] (.B
    10172191 (.W 16777183 [3, 5, 11, 13, 47] (.both 16777183 (.W 33548287 [3, 5, 17, 19, 151] (.both
    33548287 .L)))) (.W 12482321 [3] (.B 12482321 (.W 16777183 [3] (.both 16777183 .L)) (.W 15378431
    [5, 11, 13, 23, 47] (.B 15378431 (.W 16777183 [3, 5, 113] (.B 16777183 (.W 33548287 [3] (.both
    33548287 .L)) .L)) (.W 16777183 [3, 5, 113] (.both 16777183 (.W 33548287 [3, 5, 11, 17, 19, 499]
    (.both 33548287 .L)))))))))))) (.W 7629143 [3, 5, 11, 19, 23, 29, 73, 1873] (.B 7629143 (.W
    15258285 [3, 7, 13, 47] .L) (.W 10172191 [3, 5, 7, 13, 47] (.B 10172191 (.W 16777183 [3, 5, 11,
    13, 47, 71] (.both 16777183 .L)) (.W 12482321 [3] (.B 12482321 .L (.W 15378431 [5, 11, 13, 23,
    47] (.both 15378431 .L))))))))))))) (window17 (.W 3145721 [3, 11, 13, 1681] (.B 3145721 (.W
    4194271 [3, 5, 113] (.B 4194271 (.W 8388541 [3, 5, 7, 11] (.W 10172191 [3, 7, 11, 47] (.both
    10172191 .L))) (.W 8388541 [3, 5, 7, 11] (.W 10172191 [3, 11, 47] (.both 10172191 .L))))) (.W
    4194271 [3, 5, 13, 17, 113, 347] (.B 4194271 (.W 7629143 [3, 5, 11, 23, 29, 73, 113] (.B 7629143
    (.W 15258285 [3, 7, 47] .L) (.W 10172191 [3, 5, 7, 11, 47] (.both 10172191 .L)))) (.W 7629143
    [3, 5, 11, 23, 29, 73, 113, 1873] (.B 7629143 .L (.W 10172191 [3, 5, 7, 11, 47] (.both 10172191
    .L))))))))))))) (.W 1048573 [3, 7, 13, 17] (window9 (.B 1153183 (window17 (.W 4194271 [3, 5, 11,
    13, 113, 347, 1681] (.B 4194271 (.W 7629143 [3, 5, 11, 19, 29, 73] (.both 7629143 .L)) (.W
    7629143 [3, 5, 11, 19, 29, 73, 1873] (.both 7629143 .L))))) (window17 (.W 4194271 [3, 5, 11, 13,
    17, 113, 347, 1681] certificate89))))))))) (.W 262141 [3, 5] (.W 524281 [3, 5, 7, 19] (window3
    (.B 524287 (.W 1048573 [3, 7, 17] (.both 1048573 certificate30)) (.W 1048573 [3, 7, 17]
    certificate30))))))))) (.W 37591 [] (.B 37591 (.W 75181 [3, 5] (.B 75181 .U (window1 (.B 131071
    (.W 262141 [3, 23] (.W 524281 [3, 7, 11, 19] (window4 (.B 524287 (.W 1048573 [3, 5, 13] (.B
    1048573 (window15 (.W 4194271 [3, 5, 7, 11, 13, 113, 139, 1681] (.B 4194271 (window36 (.B
    4811647 (.W 6291437 [3, 5, 11, 29] certificate43) (.W 6291437 [3, 5, 11, 29] certificate44)))
    (window36 (.B 4811647 (.W 6291437 [3, 5, 11, 29, 1873] certificate43) (.W 6291437 [3, 5, 11, 29,
    1873] certificate44)))))) (window15 (.W 3145721 [3, 7, 11, 113, 139, 1681] (.B 3145721 (.W
    4194271 [3, 7] (.both 4194271 (window36 (.both 4811647 (.W 9623293 [3, 7, 11, 47] .L))))) (.W
    4194271 [3, 5, 7, 13] (.B 4194271 (window37 (.B 4811647 (.W 9623293 [3, 5, 7, 11, 23, 29, 47]
    .L) (.W 9623293 [3, 5, 7, 11, 23, 29, 47, 107] .L))) (window37 (.B 4811647 (.W 9623293 [3, 5, 7,
    11, 23, 29, 47, 1873] .L) (.W 9623293 [3, 5, 7, 11, 23, 29, 47, 107, 1873] .L)))))))))) (.W
    1048573 [3, 5, 13] (window15 (.W 4194271 [3, 5, 7, 11, 13, 113, 139, 1681] certificate89)))))))
    (.W 262141 [3, 23] (.W 524281 [3, 7, 19] (window3 (.B 524287 (window5 (.both 1048573 (.W 2097145
    [3, 5, 59, 71, 211, 233, 241, 659] .L))) (window5 (.W 2097145 [3, 5, 59, 71, 211, 233, 241, 659]
    .L)))))))))) (.W 75181 [3, 5, 7] (window1 (.B 131071 (.W 185221 [3, 7] (.B 185221 (.W 370441 [3,
    5, 11, 23] (.B 370441 (.W 524287 [3, 11, 19] (.both 524287 (.W 1048573 [3, 5, 13, 17, 179] .L)))
    (.W 524287 [3, 11, 19] (.both 524287 (window6 .L))))) (.W 370441 [3, 5, 7, 11, 23, 47] (.W
    524287 [3, 11, 19] (.both 524287 (.W 1048573 [3, 5, 7, 13, 17, 29] .L)))))) (.W 185221 [3, 7]
    (.B 185221 (.W 370441 [3, 5, 23] (.B 370441 (.W 524287 [3, 11, 19] (.B 524287 (.W 1048573 [3, 5,
    17, 179] .L) .L)) (.W 524287 [3, 11, 19] (.both 524287 .L)))) (.W 370441 [3, 5, 7, 23, 47] (.W
    524287 [3, 11, 19] (.both 524287 .L))))))))))))))
    [16381, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [15583, 9397, 73, 5] 16381 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk5 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [72073, 36037, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [16381, 15583, 9397, 73, 5] 72073) : False := by
  exact sound C
    (.W 131071 [3] (.B 131071 (.W 160183 [5] (.B 160183 .U (.W 262111 [5] (.B 262111 .U (.W 524221 [3,
    11] (window4 (.B 524287 .U (.W 1048447 [5, 7, 17] (.B 1048447 (.W 2096893 [3, 5, 7, 13, 71, 263]
    (.B 2096893 .U (.W 2562943 [3, 5, 7] (.B 2562943 .U (.W 4194271 [3, 5, 11, 13, 229] (.B 4194271
    (.W 5085841 [3] (.B 5085841 .U (.W 6290681 [3, 73] (.B 6290681 .U (.W 9225343 [3, 5, 7, 23, 47,
    359] (.B 9225343 .U (.W 18450685 [3, 5, 7, 11, 19, 23, 113] (.W 27676031 [3, 5, 11, 19, 113] (.B
    27676031 (.W 33554167 [3, 29] (.B 33554167 (window68 (.B 41007103 (.W 82014205 [3, 5, 17] (.W
    164028409 [3, 5, 7, 71] (.W 328056817 [3, 5, 7, 41] (.W 656113633 [3, 5, 7, 233, 307] (.W
    1073733343 [3, 5, 7] (.B 1073733343 (.W 1771265983 [3, 5] (.B 1771265983 (window104 (.B
    2147483647 (.W 4260888607 [3, 5] (.both 4260888607 .L)) .L)) (window104 (.B 2147483647 (.W
    4260888607 [3] (.both 4260888607 .L)) .L)))) (.W 1771265983 [3, 5] (.both 1771265983 .L))))))))
    (.W 82014205 [3, 5, 17, 23] (.W 164028409 [3, 5, 7, 71] (.W 328056817 [3, 5, 7, 41, 353] (.W
    656113633 [3, 5, 7, 233] .L)))))) (window68 (.B 41007103 (.W 82014205 [3, 5] (.W 164028409 [3,
    5, 7, 71, 367] (.W 328056817 [3, 7, 41] (.W 656113633 [3, 5, 7, 233, 307] .L)))) (.W 82014205
    [3, 5, 23] (.W 164028409 [3, 5, 7, 71, 367] (.W 328056817 [3, 5, 7, 41, 353] .L))))))) (.W
    30755327 [7] (.B 30755327 (.W 33554167 [3, 29] (.B 33554167 (window76 (.W 123021307 [3, 7, 17]
    (.B 123021307 (.W 246042613 [3, 5, 7, 173] (.W 292904671 [3, 5, 7, 41, 239] (.both 292904671 (.W
    585809341 [3, 7, 233] .L)))) (.W 246042613 [3, 5, 7, 173] (.W 292904671 [3, 5, 7, 41] (.both
    292904671 (.W 585809341 [3, 7, 11, 233] .L))))))) (window76 (.W 123021307 [3, 7] (.both
    123021307 (.W 246042613 [3, 5, 7, 173, 367] .L)))))) (.W 33554167 [3, 29] (.B 33554167 (window67
    (.B 41007103 (window70 (.B 49938431 (.W 99876861 [3, 5, 17] (.W 199753721 [3, 5, 7, 173] (.W
    399507441 [3, 5, 13, 307] (.W 799014881 [3, 5, 7, 233] .L)))) (.W 99876861 [3, 5, 7, 13, 17,
    7669] (.W 109839251 [5, 19, 17291] (.B 109839251 (.W 219678501 [3, 5, 7] (.W 439357001 [3, 5,
    307] .L)) (.W 201325001 [3, 5, 7, 19, 109, 173, 1319] (.B 201325001 (.W 292904671 [3, 7, 41]
    (.both 292904671 (.W 585809341 [3, 7, 233, 307] .L))) (.W 246042617 [5, 11, 1223] (.B 246042617
    (.W 292904671 [3, 5, 7, 41] (.both 292904671 (.W 585809341 [3, 7, 233] .L))) (.W 292904671 [3,
    5, 7, 41] (.B 292904671 (.W 402603647 [307] (.both 402603647 .L)) (.W 402603647 [3, 5, 307]
    (.both 402603647 .L))))))))))))) (window70 (.B 49938431 (.W 99876861 [3, 17] (.W 199753721 [3,
    5, 7, 173] (.W 399507441 [3, 5, 13] .L))) (.W 99876861 [3, 5, 7, 13, 17, 23, 31, 7669] (.W
    109839251 [5, 19, 17291] (.B 109839251 (.W 219678501 [3, 5, 7] .L) (.W 201325001 [3, 5, 7, 19,
    61, 109, 173, 1319] (.B 201325001 (.W 292904671 [3, 7, 41] (.both 292904671 .L)) (.W 292904671
    [3, 5, 7, 11, 41, 839, 1223] (.both 292904671 .L))))))))))) (window67 (.B 41007103 (window70 (.B
    49938431 (.W 99876861 [3, 5] (.W 199753721 [3, 5, 7, 173, 367] (.W 399507441 [3, 13, 307] .L)))
    (.W 99876861 [3, 5, 7, 13, 2707, 7669] (.W 109839251 [5, 19, 41, 17291] (.B 109839251 (.W
    219678501 [3, 5, 7, 367] .L) (.W 219678501 [3, 5, 7, 13, 19, 109, 173, 367, 1223, 1319] .L))))))
    (window70 (.B 49938431 (.W 99876861 [3] (.W 199753721 [3, 5, 7, 173, 367] .L)) (.W 99876861 [3,
    5, 7, 13, 23, 31, 2707, 7669] (.W 109839251 [5, 19, 41, 17291] (.B 109839251 (.W 219678501 [5,
    7, 367] .L) (.W 219678501 [3, 5, 7, 13, 19, 61, 109, 173, 367, 1223, 1319]
    .L))))))))))))))))))))) (.W 5085841 [3] (.B 5085841 (.W 6290681 [] (.B 6290681 .U (.W 9225343
    [3, 5, 47, 359, 1873] (.B 9225343 (.W 18450685 [3, 5, 11, 13, 19, 71] (.W 36901369 [3, 5, 19,
    29, 31, 113, 233] (.W 40686727 [3] (.B 40686727 (.W 55352057 [5, 97, 7669] (.B 55352057 .U
    (window77 (.B 67108351 .U (.W 134216701 [3, 5, 7, 17291] (.W 268433401 [3, 5, 7, 11, 883, 1223,
    1319] (.W 402603647 [3, 5, 11] (.B 402603647 (.W 805207293 [3, 233] (.W 1180843903 [3, 8941] (.B
    1180843903 (.W 2147483647 [3, 53, 137] (.both 2147483647 (.W 4294967293 [3, 5, 13] .L))) (.W
    2147483647 [3, 53, 137] (.both 2147483647 (.W 4294967293 [3, 13] .L)))))) (.W 402650111 [] (.B
    402650111 (.W 805300221 [3, 7, 233] (.W 1180843903 [3] (.B 1180843903 (.W 2147483647 [5, 31, 53]
    certificate45) (.W 2147483647 [5, 31, 53] (.both 2147483647 (.W 4294967293 [3] .L)))))) (.W
    805300221 [3, 5, 7, 29, 233, 3149, 41669] (.W 885632927 [7, 51349] (.B 885632927 (.W 1771265853
    [3, 53, 8941] (window104 (.B 2147483647 (.W 4294967293 [3, 11, 13] .L) .L))) (.W 1180843903 [3,
    59, 8941] (.B 1180843903 (.W 2147483647 [3, 5, 53, 1823, 3929] (.B 2147483647 (.W 3905925791 [3,
    5, 11, 431] (.both 3905925791 .L)) .L)) (.W 2147483647 [3, 5, 53, 1823, 3929] (.B 2147483647 (.W
    3905925791 [3, 5, 11, 107, 431] (.both 3905925791 .L)) .L))))))))))))))))) (.W 55352057 [5, 97,
    7669] (.B 55352057 (window77 (.B 67108351 .U (window85 (.W 162746911 [3, 7] (.B 162746911 (.W
    325493821 [3, 11, 83] (.W 650987641 [3, 7, 233, 281] (.W 885632911 [3] (.B 885632911 (.W
    1301975287 [3, 8941] (.B 1301975287 (.W 2147483647 [3, 5, 13] (.B 2147483647 (.W 4294967293 [3,
    7, 13] .L) .L)) (.W 2147483647 [3, 5, 13] certificate86))) (.W 1301975287 [3, 8941]
    certificate19))))) (.W 325493821 [3, 11, 83] (.W 650987641 [3, 7, 233] (.W 885632911 [17] (.B
    885632911 (.W 1771265821 [3, 8941] .L) .L))))))))) (.W 61030091 [] (.B 61030091 (window77 (.B
    67108351 (window86 (.W 268433401 [3, 7, 31, 641] (.W 536866801 [3, 5, 7] (.W 536866807 [] (.B
    536866807 .U (.W 1073733613 [3, 5, 233] (.W 1180843903 [3] (.B 1180843903 (.W 2147483647 [3, 5,
    7] (.B 2147483647 .U (.W 4294967293 [3, 5, 89] (.W 8588877823 [3] (.B 8588877823 (.W 17177755645
    [5, 7, 761] (.W 34355511289 [3, 5] (.W 68711022577 [3, 5, 11, 31] (.W 137422045153 [3, 7] (.W
    274844090305 [3, 5, 7, 11, 223] .L))))) (.W 17177755645 [5, 7, 761] (.W 34355511289 [3] (.W
    68711022577 [5, 11, 31] .L)))))))) (.W 2147483647 [3, 5, 7] (.B 2147483647 (.W 4294967293 [3,
    89] (.W 8588877823 [3, 5, 9241] (.both 8588877823 (.W 17177755645 [3, 5, 7, 761] (.W 34355511289
    [3, 5, 11] .L))))) (.W 4294967293 [3, 89] (.W 8588877823 [3, 5] (.both 8588877823 (.W
    17177755645 [3, 5, 7, 761] .L)))))))))))))) (window86 (.W 268433401 [3, 7, 641] (.W 536866801
    [3, 5, 7, 11] (.W 1073733601 [3, 5, 233] .L)))))) (window77 (.B 67108351 (.W 134216701 [3, 5, 7,
    17291] (.W 162746911 [3, 7, 31] (.B 162746911 (.W 325493821 [3, 5, 11, 1223, 1319] (.W 402603647
    [281] (.B 402603647 (.W 536866807 [] (.B 536866807 (.W 1073733613 [3, 233] (.W 1180843903 [3,
    29] (.B 1180843903 (.W 1301975287 [] (.B 1301975287 (.W 2147483647 [3, 137] (.both 2147483647
    (window110 .L))) (.W 2147483647 [3, 137] (.B 2147483647 (window109 .L) .L)))) (.W 1301975287 []
    (.B 1301975287 (.W 2147483647 [3, 137] certificate57) (.W 2147483647 [3, 137] (.B 2147483647
    (window109 .L) .L))))))) (.W 1073733613 [3, 233] (.W 1180843903 [3] (.both 1180843903
    certificate7))))) (.W 536866807 [5, 7, 3149, 41669] (.B 536866807 (.W 885632927 [3, 5, 233,
    51349] (.B 885632927 (.W 1301975287 [3, 29] certificate19) (.W 1180843903 [3, 5, 29] (.B
    1180843903 (.W 1301975287 [] (.B 1301975287 (.W 2147483647 [3, 5, 3929] (.B 2147483647 (.W
    4294967293 [3, 5, 7, 11, 431, 691] .L) .L)) (.W 2147483647 [3, 5, 433, 3929] certificate86)))
    (.W 1301975287 [] (.B 1301975287 (.W 2147483647 [3, 5, 3929] certificate86) (.W 2147483647 [3,
    5, 433, 3929] certificate86))))))) (.W 805300211 [3, 5, 233] (.B 805300211 (.W 1180843903 [3]
    (.B 1180843903 (.W 1301975287 [] certificate19) (.W 1301975287 [] (.both 1301975287 .L)))) (.W
    885632927 [51349] (.B 885632927 (.W 1301975287 [3] (.both 1301975287 .L)) (.W 1180843903 [3, 5]
    (.B 1180843903 (.W 1301975287 [] (.B 1301975287 (.W 2147483647 [5, 7, 71, 3929] certificate86)
    (.W 2147483647 [5, 7, 71, 433, 3929] certificate86))) (.W 1301975287 [] (.B 1301975287 (.W
    2147483647 [5, 7, 71, 3929] certificate86) .L))))))))))))) (.W 325493821 [3, 5, 11, 23, 1223,
    1319] (.W 402603647 [3] (.B 402603647 (.W 536866807 [] (.both 536866807 (.W 1073733613 [3, 17,
    233] .L))) (.W 536866807 [5, 7, 3149, 41669] (.B 536866807 (.W 885632927 [3, 5, 17, 233, 51349]
    (.B 885632927 .L (.W 1180843903 [3, 7, 29] (.both 1180843903 .L)))) (.W 805300211 [3, 5, 17,
    233] (.both 805300211 .L)))))))))) (.W 134216701 [3, 5, 7, 17291] (.W 162746911 [3, 7] (.B
    162746911 (.W 325493821 [3, 5, 11, 1223, 1319] (.W 402603647 [281] (.B 402603647 (.W 805207293
    [3, 233] .L) (.W 402650111 [] (.B 402650111 (.W 805300221 [3, 7, 233] .L) (.W 805300221 [3, 5,
    7, 233, 3149, 41669] .L)))))) (.W 325493821 [3, 5, 11, 23, 1223, 1319] (.W 402603647 [3] (.B
    402603647 .L (.W 402650111 [] (.B 402650111 .L (.W 805300221 [3, 5, 7, 17, 233, 3149, 41669]
    .L))))))))))))))))))) (.W 18450685 [3, 5, 11, 13, 19, 71] (.W 27676031 [3, 19, 113, 233] (.B
    27676031 (.W 40686727 [3, 29, 31] (.B 40686727 (window77 (.B 67108351 (.W 134216701 [3, 5, 7,
    71] (.W 268433401 [3, 7, 31] .L)) (.W 134216701 [3, 5, 7, 71] (.W 268433401 [3, 7] .L))))
    (window77 (.both 67108351 (.W 134216701 [3, 5, 71] .L))))) (.W 40686727 [3, 5, 29, 31] (.B
    40686727 (.W 67108351 [3, 5, 13, 97, 7669] (.B 67108351 (window87 (.W 268433401 [3, 5, 7, 31,
    173, 883, 1223, 1319] .L)) (window87 .L))) (.W 61030091 [5, 13, 97, 7669] (.B 61030091 (window77
    (.both 67108351 (window85 .L))) (window77 (.both 67108351 (window87 .L)))))))))))))) (.W 6290681
    [3, 73] (.B 6290681 (window41 (.B 9225343 (.W 18450685 [3, 5, 71, 113] (.W 33292033 [3, 5, 11,
    227] (.B 33292033 (window68 (.B 41007103 (.W 82014205 [3, 5, 7] (.W 164028409 [3, 5, 7] (.W
    328056817 [3, 5, 17] (.W 656113633 [3, 71, 233, 307] (.W 1180843903 [3, 5] (.both 1180843903
    .L)))))) (.W 82014205 [3, 5, 7] (.W 164028409 [3, 5, 7] (.W 328056817 [3, 5, 17] .L)))))
    (window68 (.B 41007103 (window78 (.B 67108351 (window86 (.W 268433401 [3, 7, 31] (.W 536866801
    [3, 5, 71, 307] .L))) (window86 (.W 268433401 [3, 7] (.W 536866801 [3, 5, 11, 13, 71, 307]
    .L))))) (window78 (.B 67108351 (.W 134216701 [3, 5, 7, 23] (.W 268433401 [3, 5, 7, 31] .L)) (.W
    134216701 [3, 5, 7, 23] (.W 268433401 [3, 5, 7] .L))))))))) (.W 18450685 [3, 5, 11, 71, 113] (.W
    33292033 [3, 11, 227] (.B 33292033 (.W 41007103 [5, 31] (.B 41007103 (.W 82014205 [3, 5] (.W
    164028409 [3, 5, 7, 173] .L)) (.W 82014205 [3, 5] .L))) (window67 (.B 41007103 (window78 (.both
    67108351 (window86 .L))) (window78 (.both 67108351 (.W 134216701 [3, 5, 7, 23] .L)))))))))) (.W
    9225343 [3, 5, 23, 47, 359, 1873] (.B 9225343 (.W 18450685 [3, 5, 7, 11, 19, 23, 71, 113] (.W
    30755327 [3, 5, 7, 11, 19, 113, 233] (.B 30755327 (.W 33292033 [] (.B 33292033 (.W 66584065 [3,
    29, 31] (.W 123021307 [3, 5, 7] (.both 123021307 .L))) (.W 66584065 [3, 29, 31] (window78 (.both
    67108351 (.W 123021307 [3, 7] (.both 123021307 .L))))))) (.W 33292033 [] (.B 33292033 (.W
    41007103 [3, 29, 31] (.both 41007103 certificate31)) (.W 41007103 [3, 29, 31] (.B 41007103
    (window70 (.B 49938431 (window77 (.both 67108351 (window86 .L))) (.W 55352057 [5, 97, 7669] (.B
    55352057 (window78 (.both 67108351 (window85 .L))) (window78 (.B 67108351 (window87 .L) (.W
    134216701 [3, 5, 7, 13, 19, 17291] .L))))))) (window70 (.B 49938431 (window77 (.B 67108351
    (window86 .L) .L)) (.W 55352057 [5, 97, 7669] (.B 55352057 (window78 (.B 67108351 (.W 134216701
    [3, 5, 23] .L) .L)) (.W 67108351 [3, 5, 31] (.B 67108351 (.W 134216701 [3, 5, 7, 19, 23, 61,
    17291] .L) (.W 134216701 [3, 5, 7, 13, 19, 23, 61, 17291] .L)))))))))))))) (.W 18450685 [3, 5,
    7, 11, 19, 23, 71, 113] (.W 27676031 [3, 5, 11, 19, 113, 233] (.B 27676031 (.W 33292033 [] (.B
    33292033 (.W 41007103 [29, 31] (.both 41007103 (.W 82014205 [3, 5] .L))) (.W 41007103 [3, 29,
    31] (.both 41007103 (window78 certificate87))))) (.W 30755327 [7] (.B 30755327 (.W 33292033 []
    (.both 33292033 (.W 66584065 [3, 5, 29, 31] .L))) (.W 33292033 [] (.B 33292033 (.W 41007103 [5,
    29, 31] (.both 41007103 (.W 82014205 [3, 5, 13, 7669] .L))) (.W 41007103 [3, 5, 29, 31] (.B
    41007103 (window70 (.B 49938431 .L (.W 67108351 [3, 5, 13, 97, 7669] certificate87))) (window70
    (.both 49938431 .L))))))))))))))))))))))) (.W 2096893 [3, 5, 7, 13, 23, 71, 263] (.W 2562943 [3,
    5, 7] (.B 2562943 (.W 4194271 [3, 5, 7, 11, 13, 61, 229] (.B 4194271 (.W 8388541 [3, 5, 13, 73,
    359, 829] (.W 9225343 [7, 47] (.B 9225343 (.W 15377657 [3, 5, 11, 17, 23] (.B 15377657 (.W
    30755313 [3, 5, 113, 1531] .L) (.W 24966167 [3, 5, 113, 1531, 2357] (.B 24966167 .L (.W 33554167
    [3, 5, 19, 787, 887] certificate88))))) (.W 15377657 [3, 5, 11, 17, 23] (.B 15377657 (.W
    30755313 [3, 11, 113, 1531] .L) (.W 24966167 [3, 11, 113, 1531, 2357] (.both 24966167 .L)))))))
    (.W 8388541 [3, 5, 13, 73, 359, 829, 1873] (window41 (.B 9225343 (.W 15377657 [3, 5, 11, 17, 23]
    (.B 15377657 (.W 30755313 [3, 5, 71, 113, 1531] .L) (.W 24966167 [3, 5, 71, 113, 1531, 2357]
    (.both 24966167 .L)))) (.W 15377657 [3, 5, 11, 17, 23] (.B 15377657 (.W 30755313 [3, 11, 71,
    113, 1531] .L) (.W 24966167 [3, 11, 71, 113, 1531, 2357] (.both 24966167 .L))))))))) (.W 4194271
    [3, 5, 7, 11, 13, 61, 229] (.B 4194271 (.W 5085841 [3] (.B 5085841 (.W 9225343 [3, 5, 7, 13, 47,
    359] (.B 9225343 (.W 18450685 [3, 5, 11, 13, 1531] (window65 certificate88)) (.W 18450685 [3, 5,
    11, 13, 1531] .L))) (.W 9225343 [3, 5, 7, 13, 23, 47, 73, 359, 829] (.both 9225343 (.W 18450685
    [3, 5, 7, 11, 17, 23, 113, 1531] .L))))) (.W 5085841 [3] (.B 5085841 (.W 9225343 [3, 5, 13, 47,
    359, 1873] (.both 9225343 (.W 18450685 [3, 5, 11, 13, 71, 1531] .L))) (.W 9225343 [3, 5, 13, 23,
    47, 73, 359, 829, 1873] (.both 9225343 (.W 18450685 [3, 5, 7, 11, 17, 23, 71, 113, 1531]
    .L))))))))))))))))))) (.W 160183 [5] (.B 160183 (.W 262111 [5] (.B 262111 .U (window2 (window4
    (.B 524287 (.W 1048447 [3, 7, 17] (.B 1048447 .U (.W 1048573 [] (.B 1048573 .U (.W 1281463 [3]
    (.B 1281463 .U (.W 2562925 [3, 5, 7, 23, 71, 263] (.W 3145721 [3, 11, 61] (.B 3145721 (.W
    6291441 [3, 5, 7] (.W 9225343 [3, 5, 47] (.B 9225343 (.W 18450685 [3, 19, 113, 1531] (.W
    36901369 [3, 5, 31, 79, 887] (.W 73802737 [3, 5, 11] .L))) (.W 18450685 [3, 11, 19, 113, 1531]
    (.W 36901369 [3, 31, 79, 887] .L))))) (.W 3844391 [13, 229] (.B 3844391 (.W 7688781 [3, 5, 7]
    (.W 9225343 [3, 5, 47] (.B 9225343 (window50 (.both 15377563 certificate23)) (window50 (.B
    15377563 (window57 (.B 16777183 (.W 33554365 [3, 5, 11, 887] (.W 67108729 [3, 5, 11, 31] .L))
    (.W 33554365 [3, 5, 11, 887] .L))) certificate32))))) (.W 7688781 [3, 5, 7, 13, 23, 73, 359,
    829] (.W 9225343 [3, 5, 47, 131] (.B 9225343 (.W 15377567 [3, 5, 11, 17, 23, 47] (.B 15377567
    (window57 (.both 16777183 (.W 33554365 [3, 5, 887] .L))) (window57 (.B 16777183 (.W 24966167 [3,
    5, 79] (.B 24966167 .L (.W 49932333 [3, 5, 11, 19, 31, 787, 887] .L))) (.W 24966167 [3, 5, 79]
    (.both 24966167 .L)))))) (.W 15377567 [3, 5, 11, 17, 23, 47] (.B 15377567 certificate32
    (window57 (.both 16777183 (.W 24966167 [3, 11, 79] (.both 24966167 .L)))))))))))))))))))) (.W
    1048447 [3, 7, 17] (.B 1048447 (.W 1281463 [3] (.B 1281463 (.W 2096893 [3, 5, 71, 263] (.B
    2096893 (.W 4193785 [5, 7, 11, 13, 229] (.W 8387569 [3, 5, 17, 73, 359] (window41 (.B 9225343
    (.W 12581357 [7, 23] (.B 12581357 (.W 25162713 [3, 5, 113] (.W 50325425 [3, 5, 31] .L)) (.W
    25162713 [3, 5, 7, 11, 113] (.W 49938431 [3, 5, 19, 31, 97] (.both 49938431 .L))))) (.W 12581357
    [7, 23] (.B 12581357 (.W 25162713 [3, 11, 113] (.W 50325425 [3, 5, 31] .L)) (.W 25162713 [3, 5,
    7, 11, 113] (.W 27676031 [5, 19] (.B 27676031 (.W 55352061 [3, 5, 31] .L) (.W 49938431 [3, 5,
    31, 97] (.both 49938431 .L))))))))))) (.W 4193785 [5, 7, 11, 13, 229] (.W 6290681 [3, 73] (.B
    6290681 (window41 (.B 9225343 (.W 18450685 [3, 7, 113] .L) (.W 18450685 [3, 7, 11, 113] .L)))
    (.W 9225343 [3, 5, 17, 47, 359] (.both 9225343 (.W 18450685 [3, 5, 7, 11, 19, 23, 113]
    .L)))))))) (.W 2096893 [3, 5, 71, 263] (.B 2096893 (.W 3844391 [3, 5, 7, 11, 13, 229] (.B
    3844391 (.W 7688781 [3, 5] (window41 (.both 9225343 certificate67))) (.W 7688781 [3, 5, 73, 359]
    (.W 9225343 [3, 47, 131] (.both 9225343 (.W 12581357 [3, 23] (.both 12581357 .L))))))) (.W
    3844391 [3, 5, 7, 11, 13, 229] (.B 3844391 (.W 7688781 [3, 5] (.W 9225343 [3, 5, 47] (.both
    9225343 .L))) (.W 6290681 [3, 5, 73] (.B 6290681 (window41 (.both 9225343 .L)) (.W 9225343 [3,
    5, 47, 131, 359] (.both 9225343 .L)))))))))) (.W 1281463 [3] (.B 1281463 (.W 2562925 [3, 5, 7,
    23, 71, 263] (.W 5125849 [3, 5, 7, 11, 13, 61, 229] (.W 9225343 [3, 5, 13, 17, 47, 73, 359, 829]
    (.both 9225343 .L)))) (.W 2562925 [3, 5, 7, 23, 71, 263] (.W 3844391 [3, 11, 13, 61, 229] (.B
    3844391 (.W 7688781 [3, 5, 7] .L) (.W 7688781 [3, 5, 7, 13, 73, 359, 829] .L))))))))))))) (.W
    262111 [5] (.B 262111 (.W 524221 [3] (.B 524221 (window3 (.B 524287 (.W 1048573 [5, 7, 17] (.B
    1048573 (.W 2097145 [3, 5, 7, 71, 263] (.W 2562943 [5, 7] (.B 2562943 .U (.W 5085841 [3, 5, 11,
    13, 41, 229] (.B 5085841 (.W 6291437 [29] (.B 6291437 .U (.W 9225343 [3, 5, 7, 47, 359] (.B
    9225343 (.W 18450685 [3, 5, 7, 11, 13, 1447] (.W 36901369 [3, 5, 13, 19, 31] (.W 40686727 [3]
    (.B 40686727 (.W 55352057 [5, 53, 7669] (.B 55352057 .U (.W 110704113 [3, 5, 7, 19, 29] (.W
    221408225 [3, 5, 7, 13, 1223, 3089] (.W 442816449 [3, 5, 11, 17, 883, 967, 3149] (.W 885632897
    [3, 5, 29, 47, 233, 41669, 51349] (.W 885632927 [] (.B 885632927 (.W 1771265853 [3, 43, 53]
    (window101 (.B 2147477503 (window102 (.both 2147483647 (.W 4294967293 [3, 5, 11, 37] .L))) .L)))
    (.W 1180843903 [3, 43, 59] (.B 1180843903 (.W 2147477503 [3, 5, 53, 163, 349] (.both 2147477503
    certificate8)) (.W 2147477503 [3, 5, 53, 163, 349] (.both 2147477503 .L)))))))))))) (.W 55352057
    [5, 53, 7669] (.B 55352057 (.W 110704113 [3, 29] (.W 162746911 [3, 7, 13] (.B 162746911 (.W
    325493821 [3, 17, 83] (.W 650987641 [3, 5, 233, 281] (.W 885632911 [3] (.B 885632911 (.W
    1301975287 [3, 43] (.B 1301975287 (.W 2147477503 [3, 13] (.B 2147477503 (window102 (.both
    2147483647 (.W 4294967293 [3, 5, 7, 37] .L))) .L)) (.W 2147477503 [3, 13] (.both 2147477503
    .L)))) (.W 1301975287 [3, 43] (.both 1301975287 certificate68)))))) (.W 325493821 [3, 17, 83]
    (.W 650987641 [3, 5, 233] (.W 885632911 [17] (.B 885632911 (.W 1771265821 [3, 43] .L) .L)))))))
    (.W 61030091 [] (.B 61030091 (.W 122060181 [3, 7, 29] (.W 244120361 [3, 7, 13] (.W 488240721 [3,
    5, 17, 641] (.W 976481441 [3, 5, 233] .L)))) (.W 122060181 [3, 5, 7, 19, 29] (.W 162746911 [3,
    7, 13] (.B 162746911 (.W 325493821 [3, 5, 11, 17, 1223, 3089] (.W 650987641 [3, 5, 11, 233, 281,
    967, 3149, 41669] .L)) (.W 325493821 [3, 5, 11, 17, 23, 1223, 3089] (.W 650987641 [3, 5, 11,
    233, 967, 3149, 41669] .L))))))))))))) (.W 18450685 [3, 5, 7, 11, 13, 1447] (.W 27676031 [3, 13,
    19, 31] (.B 27676031 (.W 40686727 [3, 5, 31] (.both 40686727 (.W 81373453 [3, 29] (.W 162746905
    [3, 7, 13, 71] .L)))) (.W 40686727 [3, 5, 31] (.B 40686727 (.W 81373453 [3, 5, 13, 29, 53, 7669]
    (.W 162746905 [3, 5, 7, 13, 19, 173] .L)) (.W 61030091 [5, 13, 53, 7669] (.B 61030091 (.W
    122060181 [3, 29] .L) (.W 122060181 [3, 5, 7, 19, 29] .L)))))))))))) (.W 6291437 [3, 29, 73] (.B
    6291437 (window41 (.B 9225343 (.W 18450685 [3, 5, 113, 1447] (.W 36901369 [3, 5, 11, 19, 31] (.W
    41007103 [3] (.B 41007103 (.W 82014205 [3, 5, 7, 29] (.W 164028409 [3, 5, 7, 11, 19] (.W
    328056817 [3, 5, 7, 17] .L))) (.W 82014205 [3, 5, 7, 23, 29] (.W 164028409 [3, 7, 11, 19] (.W
    328056817 [3, 5, 7, 17, 353] .L))))))) (.W 18450685 [3, 5, 11, 113, 1447] (.W 36901369 [3, 11,
    19, 31] (.W 41007103 [3, 5] (.B 41007103 (.W 82014205 [3, 5, 7, 29] (.W 164028409 [3, 5, 7, 11,
    19, 173] .L)) (.W 82014205 [3, 5, 7, 23, 29] .L))))))) (.W 9225343 [3, 5, 7, 23, 47, 359] (.B
    9225343 (.W 18450685 [3, 5, 7, 11, 23, 113, 1447] (.W 30755327 [3, 5, 7, 11, 13, 19, 31] (.B
    30755327 (.W 61510653 [3, 5, 31] (.W 123021305 [3, 5, 7, 29] .L)) (window67 (.B 41007103
    (window70 (.B 49938431 (.W 99876861 [3, 5, 7, 29] .L) (.W 55352057 [5, 53, 7669] (.B 55352057
    (.W 110704113 [3, 5, 29] .L) (.W 110704113 [3, 5, 7, 19, 29] .L))))) (window70 (.B 49938431 (.W
    99876861 [3, 7, 29] .L) (.W 55352057 [5, 53, 7669] (.B 55352057 (.W 110704113 [3, 5, 23, 29] .L)
    (.W 110704113 [3, 5, 7, 19, 23, 29, 31] .L)))))))))) (.W 18450685 [3, 5, 7, 11, 23, 113, 1447]
    (.W 27676031 [3, 5, 11, 13, 19, 31] (.B 27676031 (window67 (.B 41007103 (.W 82014205 [3, 5, 29]
    .L) (.W 82014205 [3, 5, 23, 29] .L))) (.W 30755327 [7] (.B 30755327 (.W 61510653 [3, 5, 31] .L)
    (window67 (.B 41007103 (window70 (.B 49938431 .L (.W 99876861 [3, 5, 7, 13, 29, 53, 7669] .L)))
    (window70 (.both 49938431 .L)))))))))))))))))) (.W 2097145 [3, 5, 7, 71, 263] (.W 2562943 [3, 5,
    7] (.B 2562943 (.W 3145721 [5, 11] (.B 3145721 (.W 6291441 [3, 5, 41] (window41 (.B 9225343 (.W
    18450685 [3, 19, 113, 1447] (.W 36901369 [3, 5, 31, 2357] .L)) (.W 18450685 [3, 11, 19, 113,
    1447] (.W 36901369 [3, 31, 2357] .L))))) (.W 6291441 [3, 5, 13, 29, 41, 73, 229] (.W 9225343 [3,
    5, 23, 47, 359] (.B 9225343 (.W 15377657 [3, 7, 11, 23, 47] (.B 15377657 (.W 16777183 [113,
    1447] (.both 16777183 (.W 33554365 [3, 5] .L))) (.W 16777183 [113, 1447] (.both 16777183 (.W
    33554365 [3, 5, 19, 31, 2357] .L))))) (.W 15377657 [3, 5, 7, 11, 23, 47] (.B 15377657 (.W
    16777183 [113, 1447] (.B 16777183 (.W 33554365 [3, 11] .L) .L)) (.W 16777183 [113, 1447] (.both
    16777183 (.W 27676031 [3, 5, 11, 19, 31, 2357] (.both 27676031 .L))))))))))) (.W 3145721 [5, 11]
    (.B 3145721 (.W 5085841 [3, 5, 41] (.B 5085841 (window41 (.both 9225343 (.W 18450685 [3, 13, 19,
    1447] .L))) (window41 (.B 9225343 (.W 18450685 [3, 5, 19, 113, 1447] .L) (.W 18450685 [3, 5, 11,
    19, 113, 1447] .L))))) (.W 5085841 [3, 5, 13, 41, 229] (.B 5085841 (.W 9225343 [3, 5, 23, 29,
    47, 359] (.B 9225343 (.W 16777183 [7, 11, 13, 47, 1447] (.both 16777183 .L)) (.W 16777183 [5, 7,
    11, 13, 47, 1447] (.both 16777183 .L)))) (.W 9225343 [3, 5, 23, 29, 47, 73, 359] (.both 9225343
    (.W 16777183 [3, 5, 7, 11, 23, 47, 113, 1447] (.both 16777183 .L))))))))))))) (.W 1048573 [5, 7,
    17] (.W 2097145 [3, 5, 7, 71, 263] (.W 2562943 [5, 7] (.B 2562943 (.W 5125885 [3, 5, 11, 13, 41,
    229] .L) (.W 5085841 [3, 5, 11, 13, 41, 229] (.both 5085841 .L)))))))) (window3 (.B 524287 (.W
    1048573 [3, 5, 7, 17] (.B 1048573 (.W 2097145 [3, 5, 7, 13, 71, 263] (.W 2562943 [5, 7] (.B
    2562943 (.W 5125885 [3, 5, 7, 11, 13, 229] (.W 6291437 [5, 17, 73] (.B 6291437 (.W 9225343 [3,
    47, 137] (.both 9225343 .L)) (.W 9225343 [3, 5, 7, 47, 137, 359] (.both 9225343 .L))))) (.W
    5085841 [3, 5, 7, 11, 13, 229] (.B 5085841 (.W 6291437 [17] (.B 6291437 (.W 9225343 [47, 137]
    (.both 9225343 .L)) (.W 9225343 [5, 7, 47, 137, 359] (.both 9225343 .L)))) (.W 6291437 [3, 17,
    73] (.B 6291437 (.W 9225343 [3, 47, 137] (.both 9225343 .L)) (.W 9225343 [3, 5, 7, 23, 47, 137,
    359] (.both 9225343 .L))))))))) (.W 2097145 [3, 5, 7, 13, 71, 263] (.W 2562943 [3, 5, 7] (.B
    2562943 (.W 3145721 [7, 11] (.B 3145721 (.W 6291441 [3, 5] .L) (.W 6291441 [3, 5, 13, 17, 73,
    229] .L))) (.W 3145721 [7, 11] (.B 3145721 (.W 5085841 [3, 5] (.both 5085841 .L)) (.W 5085841
    [3, 5, 13, 229] (.both 5085841 .L))))))))) (.W 1048573 [3, 5, 7, 17] (.W 2097145 [3, 5, 7, 13,
    71, 263] (.W 2562943 [5, 7] (.B 2562943 (.W 5125885 [3, 5, 7, 11, 13, 229] .L) (.W 5085841 [3,
    5, 7, 11, 13, 229] (.both 5085841 .L)))))))))) (.W 524221 [3] (window4 (.B 524287 (.W 1048447
    [5, 7, 17] (.B 1048447 (.W 1048573 [] (.B 1048573 (.W 2096893 [3, 5, 7, 71, 263] (.both 2096893
    certificate24)) (.W 2096893 [3, 5, 7, 71, 263] (.both 2096893 certificate9)))) (.W 1048573 []
    (.B 1048573 (.W 2097145 [3, 5, 7, 23, 71, 263] (.W 2562943 [5, 7] (.B 2562943 (.W 5125885 [3, 5,
    7, 11, 13, 61, 229] .L) (.W 5085841 [3, 5, 7, 11, 13, 61, 229] (.both 5085841 .L))))) (.W
    2097145 [3, 5, 7, 23, 71, 263] (.W 2562943 [3, 5, 7] (.both 2562943 .L))))))) (.W 1048447 [5, 7,
    17] (.B 1048447 (.W 2096893 [3, 5, 7, 71, 263] .L) (.W 2096893 [3, 5, 7, 23, 71, 263]
    .L))))))))))))
    [72073, 36037, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [16381, 15583, 9397, 73, 5] 72073 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk6 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [36037, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [72073, 16381, 15583, 9397, 73, 5] 72073) : False := by
  exact sound C
    (.W 131071 [3] (.B 131071 (.W 160183 [3] (.B 160183 (.W 262111 [5] (.B 262111 (.W 524221 [3, 5, 11]
    (.B 524221 (window4 (.B 524287 (window7 (.B 1048573 (window9 (.B 1153183 .U (window10 (.B
    1281463 .U (window25 (.W 3844391 [3, 5, 11, 13, 17] (.B 3844391 (window33 (.B 4194271 .U
    (window39 (.W 15377563 [3, 7, 11, 47] (.B 15377563 (.W 30755125 [3, 7, 71, 113, 1447] (.W
    33292033 [5] (.B 33292033 .U (.W 66584065 [3, 5, 7, 31] (window79 (.B 67108351 .U (.W 134216701
    [3, 5, 19, 257] (.W 146454367 [3, 7, 13] (.B 146454367 (.W 292908733 [3, 11, 17] (.W 585817465
    [3, 5, 13, 233] (.W 1171634929 [3, 43, 8941] (.W 2147477503 [3, 5, 13] (.both 2147477503 .L)))))
    (.W 292908733 [3, 7, 11, 17, 131] (.W 585817465 [3, 5, 13, 19, 233] (.W 1171634929 [3, 5, 7, 41,
    43, 8941] .L)))))))))))) (.W 30755125 [3, 7, 71, 113, 1447] (.W 33292033 [3] (.B 33292033
    (window74 (.W 133168129 [3, 5, 29] (.W 246041023 [3, 7, 13] (.both 246041023 (.W 492082045 [3,
    17, 19] .L))))) (.W 66584065 [3, 5, 7, 31] (window79 (.B 67108351 (window88 (.W 146454367 [7,
    13, 31] (.B 146454367 (.W 246041023 [] (.B 246041023 (.W 492082045 [3, 13, 17] .L) .L)) (.W
    246041023 [3] (.both 246041023 (.W 492082045 [3, 7, 17, 19, 131] .L)))))) (window88 (.W
    146454367 [3, 7, 13] (.B 146454367 (.W 246041023 [] (.both 246041023 .L)) (.W 246041023 [3]
    (.both 246041023 .L)))))))))))))))) (window33 (.B 4194271 (.W 6291437 [3, 5, 29, 73] (.B 6291437
    .U (.W 12582873 [3, 5, 7, 11, 23, 47, 113, 131] (.W 13838207 [5, 11] (.B 13838207 (.W 27676413
    [3, 79, 113, 1447] (window63 (.B 33554167 .U (.W 67108333 [3, 5, 11, 29, 31, 373] (.W 134216665
    [3, 5, 19] (.W 268433329 [3, 7, 11, 13, 17, 43, 131, 367] (.W 536866657 [3, 5, 7] (.W 1073733313
    [3, 5, 7, 43, 233, 389] .L)))))))) (.W 15377567 [] (.B 15377567 (.W 30755133 [3, 7, 113, 1447]
    (window63 (.B 33554167 (.W 67108333 [3, 5, 7, 29, 31] (.W 134216665 [3, 5, 17, 19] (.W 146454367
    [3, 7, 13] (.B 146454367 .U (.W 292908733 [3, 5, 7, 17, 131, 281] (.W 585817465 [3, 5, 19, 233]
    (.W 1073733343 [3, 5, 7, 41, 43] (.B 1073733343 (.W 2130434143 [3, 5] (.B 2130434143 (.W
    2147477503 [5] (.B 2147477503 (window102 (.B 2147483647 (window110 (.W 8589934585 [3, 17, 173,
    9241] .L)) (window110 .L))) (window102 (.both 2147483647 (window110 .L))))) (.W 2147477503 [3,
    5] (.B 2147477503 (window102 (.B 2147483647 (.W 4261412863 [3, 7] (.both 4261412863 (.W
    8522825725 [3, 5, 37, 173, 9241] .L))) certificate69)) certificate10)))) (.W 2130434143 [3, 5]
    (.B 2130434143 (window101 certificate4) (window101 (.B 2147477503 (window102 (.both 2147483647
    certificate69)) certificate10)))))))))))) (.W 67108333 [3, 5, 7, 29, 31] (.W 134216665 [3, 5,
    19] (.W 146454367 [7, 13, 367] (.B 146454367 (.W 292908733 [3, 17, 281] (.W 585817465 [3, 5, 7,
    13, 233] .L)) (.W 292908733 [3, 7, 17, 131, 281] (.W 585817465 [3, 5, 7, 19, 233] .L)))))))))
    (.W 30755133 [3, 5, 7, 13, 19, 31, 59, 79, 113, 1447] (window64 (.B 33554167 (.W 49938431 [3, 5,
    7, 11, 31] (.B 49938431 (.W 99876861 [3, 5, 17, 29] (.W 199753721 [3, 7, 13] (.W 399507441 [3,
    5, 7, 13, 17, 19] .L))) (.W 55352831 [5, 17, 53, 7669] (.B 55352831 (.W 110705661 [3, 5, 17, 29]
    (.W 221411321 [3, 7, 13, 19, 43] (.W 442822641 [3, 5, 7, 17, 131] .L))) (.W 61510271 [] (.B
    61510271 (.W 123020541 [3, 5, 17, 29] (.W 146454367 [3, 7, 13, 19] (.B 146454367 (.W 292908733
    [3, 5, 17, 37] .L) (.W 292908733 [3, 5, 7, 17, 37, 131] .L)))) (.W 123020541 [3, 5, 7, 17, 19,
    29, 1487] (.W 123020543 [] (.B 123020543 (.W 146454367 [3, 7, 13, 19] (.B 146454367 (.W
    292908733 [3, 5, 17] .L) (.W 292908733 [3, 5, 7, 17, 131] .L))) (.W 146454367 [3, 7, 13, 19] (.B
    146454367 (.W 201325001 [3, 3089] (.B 201325001 (.W 402650001 [3, 7, 13, 17] .L) (.W 246041087
    [5, 1223] (.B 246041087 .L (.W 492082173 [3, 5, 7, 11, 13, 17, 967, 3149] .L))))) (.W 201325001
    [3, 43, 109, 3089] (.B 201325001 (.W 402650001 [3, 7, 17, 19, 131] .L) (.W 219681551 [5, 1223]
    (.B 219681551 .L (.W 246041087 [97, 577] (.B 246041087 .L (.W 399456401 [3, 5, 7, 17, 19, 131]
    (.both 399456401 .L))))))))))))))))))) (.W 49938431 [3, 5, 7, 11, 31] (.B 49938431 (.W 99876861
    [3, 5, 29] (.W 199753721 [3, 7, 13, 367] .L)) (.W 55352831 [5, 17, 53, 2707, 7669] (.B 55352831
    (.W 110705661 [3, 5, 29] (.W 221411321 [3, 7, 13, 19, 43, 367] .L)) (.W 61510271 [] (.B 61510271
    (.W 123020541 [3, 5, 29] (.W 146454367 [3, 7, 13, 19, 367] (.B 146454367 (.W 292908733 [3, 17,
    37] .L) (.W 292908733 [3, 7, 17, 37, 131] .L)))) (.W 123020541 [3, 5, 7, 19, 29, 41, 1487] (.W
    123020543 [] (.B 123020543 (.W 146454367 [3, 7, 13, 19, 367] (.B 146454367 (.W 292908733 [3, 17]
    .L) (.W 292908733 [3, 7, 17, 131] .L))) (.W 146454367 [3, 7, 13, 19, 367] (.B 146454367 (.W
    246041087 [3, 5, 13, 1223, 3089] (.both 246041087 .L)) (.W 219681551 [3, 5, 13, 43, 109, 1223,
    3089] (.both 219681551 .L))))))))))))))))))))))) (.W 6291437 [3, 5, 29, 73, 1873] (.B 6291437
    (.W 12582873 [3, 11, 47] (.W 25165745 [3, 7, 71, 79, 113, 1447] (.W 33292033 [19] (.B 33292033
    (.W 66584065 [3, 31] (.W 133168129 [3, 5, 11, 29] .L)) (.W 66584065 [3, 7, 11, 31] (window79
    (.both 67108351 (.W 134216701 [3, 5, 11, 19] .L)))))))) (.W 12582873 [3, 5, 7, 11, 23, 47, 113,
    131] (.W 13838207 [5, 11] (.B 13838207 (.W 27676413 [3, 71, 79, 113, 1447] (.W 33292033 [3] (.B
    33292033 (.W 66584065 [3, 5, 31, 373] .L) (.W 66584065 [3, 5, 11, 31, 373] .L)))) (.W 15377567
    [] (.B 15377567 (.W 30755133 [3, 7, 71, 113, 1447] certificate33) (.W 30755133 [3, 5, 7, 13, 19,
    31, 59, 71, 79, 113, 233, 1447] (.W 33292033 [5] (.B 33292033 (.W 55352831 [3, 5, 31, 53, 7669]
    (.both 55352831 .L)) (.W 49938431 [3, 5, 7, 11, 31] (.B 49938431 (.W 67108351 [29]
    certificate87) (.W 55352831 [5, 17, 53, 97, 7669] (.both 55352831 .L)))))))))))))))))))))))
    (window9 (.B 1153183 (window10 (.B 1281463 .U (window25 (.W 3145721 [3, 5, 11] (.B 3145721
    (window33 (.B 4194271 .U (window39 (.W 16777081 [3, 13, 19, 47, 113, 1447] (.W 33292033 [3, 71,
    79] (.B 33292033 (window74 (.W 133168129 [3, 5, 29] (.W 201326143 [3, 7, 283] (.both 201326143
    .L)))) (.W 66584065 [3, 5, 11, 31] (window79 (.B 67108351 (window88 (.W 201326143 [3, 7, 31, 43,
    283] (.both 201326143 .L))) (window88 (.W 201326143 [3, 7, 43, 283] (.both 201326143
    .L)))))))))))) (.W 3844391 [13] (.B 3844391 (window33 (.B 4194271 .U (window39 (.W 15377563 [3,
    13, 47] (.B 15377563 (window59 (.B 16777183 (.W 33292033 [3, 5] (.B 33292033 (window74 (.W
    133168129 [3, 5, 29, 257] (.W 266336257 [3, 7, 19, 283] (.W 532672513 [3, 5, 17] (.W 1065345025
    [3, 5, 233] (.W 2130690049 [3, 5, 13, 43] .L)))))) (window74 (window79 (.B 67108351 (.W
    134216701 [3, 19, 257] (.W 268433401 [3, 7, 17, 19, 31, 283] (.W 536866801 [3, 5, 167] (.W
    536866807 [] (.both 536866807 (.W 1073733613 [3, 5, 43, 233] .L)))))) (.W 134216701 [3, 5, 19,
    257] (.W 268433401 [3, 7, 17, 19, 283] (.W 536866801 [3, 5, 11, 13, 167] .L)))))))) (.W 33292033
    [3, 5] (.B 33292033 (window74 (.W 133168129 [3, 5, 29, 257] (.W 266336257 [3, 7, 283] .L)))
    (window74 (window79 (.B 67108351 (.W 134216701 [3, 5, 19, 109, 257] (.W 268433401 [3, 7, 17, 31,
    283] .L)) (.W 134216701 [3, 5, 19, 109, 257] (.W 268433401 [3, 7, 17, 283] .L))))))))) (window59
    (.B 16777183 (.W 33292033 [3] (.B 33292033 (window74 (.W 133168129 [3, 5, 29] (.W 246041023 [3,
    7, 19, 283] (.both 246041023 .L)))) (window74 (window79 (.B 67108351 (.W 134216701 [3, 19] (.W
    246041023 [7, 19, 31, 283] (.both 246041023 .L))) (window88 (.W 246041023 [3, 7, 19, 283] (.both
    246041023 .L)))))))) (.W 33292033 [3] (.B 33292033 (window74 (.W 133168129 [3, 5, 29] .L))
    (window74 (window79 (.both 67108351 (.W 134216701 [3, 5, 19, 109] .L))))))))))))) (window33 (.B
    4194271 (.W 8388541 [3, 5, 19, 23, 29, 73, 131] (.W 15377567 [3, 5, 7, 11, 13, 23, 47] (.B
    15377567 (window56 (.B 16777183 (window63 (.B 33554167 (.W 67108333 [5, 7, 29, 31] (.W 134216665
    [3, 17, 19] (.W 268433329 [3, 7, 17, 19, 281, 283] (.W 536866657 [3, 5, 167] .L)))) (.W 67108333
    [5, 7, 29, 31] (.W 134216665 [3, 19] (.W 268433329 [3, 7, 17, 19, 281, 283, 367] .L)))))
    (window63 (.B 33554167 (.W 67108333 [3, 5, 7, 29, 31] (.W 134216665 [3, 5, 17, 19, 109] (.W
    268433329 [3, 7, 17, 281, 283] .L))) (.W 67108333 [3, 5, 7, 29, 31] (.W 134216665 [3, 5, 19,
    109] .L)))))) (window56 (.B 16777183 (.W 33554167 [3, 5, 17, 19, 31, 79] (.B 33554167 (window72
    (.B 49938431 (.W 99876861 [3, 5, 17, 29] (.W 199753721 [3, 7, 19, 283] (.W 399507441 [3, 5, 7,
    13, 17] .L))) (.W 61510271 [5, 83, 7669] (.B 61510271 (.W 123020541 [3, 5, 17, 29] (.W 246041081
    [3, 7, 19, 283] .L)) (.W 100663097 [3, 5, 7, 17, 19, 29] (.B 100663097 (.W 201326193 [3, 7, 19,
    43, 283] .L) (.W 123020543 [5, 7] (.B 123020543 (.W 246041085 [3, 7, 19, 283] .L) (.W 201325001
    [3, 7, 19, 43, 109, 283, 3089] (.both 201325001 .L)))))))))) (window72 (.B 49938431 (.W 99876861
    [3, 5, 29] (.W 199753721 [3, 7, 19, 283, 367] .L)) (.W 61510271 [5, 83, 2707, 7669] (.B 61510271
    (.W 123020541 [3, 5, 29] (.W 246041081 [3, 7, 19, 283, 367] .L)) (.W 100663097 [3, 5, 7, 19, 29,
    41] (.B 100663097 (.W 201326193 [3, 7, 19, 43, 283, 367] .L) (.W 123020543 [5, 7] (.B 123020543
    (.W 246041085 [3, 7, 19, 283, 367] .L) (.W 246041085 [3, 5, 7, 13, 19, 43, 109, 283, 367, 577,
    1223, 3089] .L))))))))))) (.W 33554167 [3, 5, 17, 19, 31, 79] (.B 33554167 (window72 (.B
    49938431 (.W 99876861 [3, 5, 17, 29] (.W 199753721 [3, 7, 283] .L)) (.W 61510271 [5, 19, 83,
    7669] (.B 61510271 (.W 123020541 [3, 5, 17, 29] .L) (.W 123020541 [3, 5, 7, 17, 19, 29] .L)))))
    (window72 (.B 49938431 (.W 99876861 [3, 5, 29] .L) (.W 61510271 [5, 19, 83, 2707, 7669] (.B
    61510271 (.W 123020541 [3, 5, 29] .L) (.W 123020541 [3, 5, 7, 17, 19, 29, 41] .L)))))))))))) (.W
    8388541 [3, 5, 19, 23, 29, 73, 131, 1873] (.W 15377567 [3, 5, 7, 11, 13, 23, 47] (.B 15377567
    (window59 (.both 16777183 certificate33)) (window59 (.B 16777183 (.W 33292033 [3, 5, 17, 19, 31,
    79, 233] (.B 33292033 (.W 61510271 [3, 5, 31, 83, 7669] (.both 61510271 .L)) (window72 (.both
    49938431 .L)))) (.W 33292033 [3, 5, 17, 19, 31, 79, 233] (.B 33292033 (.W 61510271 [3, 5, 19,
    31, 83, 7669] (.both 61510271 .L)) (window72 (.both 49938431 .L)))))))))))))))))) (window10 (.B
    1281463 (window25 (.W 3145721 [5, 11] (.B 3145721 (window33 (.B 4194271 .U (window39 (.W
    16777081 [3, 7, 11, 19, 47, 113, 1447] (.W 33292033 [3, 7, 71] (.B 33292033 (window74 (.W
    133168129 [3, 5, 29] .L)) (.W 66584065 [3, 5, 7, 31] (window79 (.both 67108351 (window88
    .L)))))))))) (.W 4194271 [5, 13, 17, 41] (.B 4194271 (.W 8388541 [3, 5, 17, 23, 29, 73, 113] (.W
    13838207 [3, 7, 11, 23, 47] (.B 13838207 (window56 (.B 16777183 (window63 (.B 33554167 (.W
    67108333 [5, 29, 31, 373] (.W 134216665 [3, 17, 19] (.W 164027263 [3, 7, 19] (.both 164027263
    .L)))) (.W 67108333 [5, 29, 31, 373] (.W 134216665 [3, 19] .L)))) (window63 (.B 33554167 (.W
    67108333 [3, 5, 29, 31, 373] (.W 134216665 [3, 5, 17, 19, 109] .L)) (.W 67108333 [3, 5, 29, 31,
    373] (.W 134216665 [3, 5, 19, 109] .L)))))) (.W 16777183 [3, 5, 113, 1447] (.B 16777183 (.W
    33554167 [3, 5, 7, 19, 31, 59, 97] (.B 33554167 (window71 (.B 49938431 (.W 99876861 [3, 5, 17,
    29] .L) (.W 55352831 [5, 17, 7669] (.B 55352831 (.W 110705661 [3, 5, 17, 29] .L) (.W 100663097
    [3, 5, 7, 17, 19, 29, 10357] (.both 100663097 .L)))))) (window71 (.B 49938431 (.W 99876861 [3,
    5, 29] .L) (.W 55352831 [5, 17, 2707, 7669] (.B 55352831 (.W 110705661 [3, 5, 29] .L) (.W
    100663097 [3, 5, 7, 19, 29, 41, 10357] (.both 100663097 .L)))))))) (.W 33554167 [3, 5, 7, 19,
    31, 59, 97] (.B 33554167 (window71 (.B 49938431 (.W 99876861 [3, 5, 17, 29] .L) (.W 55352831 [5,
    17, 19, 7669] (.B 55352831 (.W 110705661 [3, 5, 17, 29] .L) (.W 110705661 [3, 5, 7, 17, 19, 29,
    10357] .L))))) (window71 (.B 49938431 (.W 99876861 [3, 5, 29] .L) (.W 55352831 [5, 17, 19, 2707,
    7669] (.B 55352831 (.W 110705661 [3, 5, 29] .L) (.W 110705661 [3, 5, 7, 17, 19, 29, 41, 10357]
    .L)))))))))))) (.W 8388541 [3, 5, 17, 23, 29, 73, 113, 1873] (.W 13838207 [3, 5, 7, 11, 23, 47]
    (.B 13838207 (window59 (.both 16777183 (.W 33292033 [3] (.both 33292033 (.W 66584065 [3, 5, 31,
    373] .L))))) (.W 16777183 [5, 71, 113, 1447] (.B 16777183 (.W 33292033 [3, 5, 7, 19, 31, 59, 97,
    233] (.B 33292033 (.W 55352831 [3, 5, 31, 7669] (.both 55352831 .L)) (window71 (.both 49938431
    .L)))) (.W 33292033 [3, 5, 7, 19, 31, 59, 97, 233] (.B 33292033 .L (window71 (.both 49938431
    .L)))))))))))))) (window25 (.W 3145721 [3, 5, 11] (.B 3145721 (window33 (.B 4194271 (window39
    (.W 16777081 [3, 7, 11, 19, 47, 113, 1447] (.W 33554161 [3, 7, 79] .L))) (window39 (.W 16777081
    [3, 11, 19, 47, 113, 1447] .L)))) (.W 3844391 [13, 17] (.B 3844391 (window33 (.B 4194271
    (window39 (.W 15377563 [3, 7, 11, 47] (.B 15377563 (window56 (.both 16777183 (.W 33554167 [3, 5,
    7] certificate88))) (window56 (.both 16777183 (.W 33554167 [3, 7] certificate88)))))) (window39
    (.W 15377563 [3, 11, 47] (.B 15377563 (window59 (.B 16777183 (.W 33292033 [3, 5, 7] (.both
    33292033 .L)) .L)) (window59 (.both 16777183 .L))))))) (window33 (.B 4194271 (.W 8388541 [3, 5,
    23, 29, 73, 113, 131] (.W 13838207 [3, 7, 11, 23, 47] (.B 13838207 (window56 (.B 16777183 (.W
    33554167 [3, 79] certificate88) .L)) (.W 15377567 [] (.B 15377567 (window56 (.B 16777183 (.W
    33554167 [3, 7] certificate88) .L)) (window56 (.both 16777183 (.W 33554167 [3, 5, 7, 19, 31, 59,
    79] certificate88)))))))) (.W 8388541 [3, 5, 23, 29, 73, 113, 131, 1873] (.W 13838207 [3, 5, 7,
    11, 23, 47] (.B 13838207 .L (.W 15377567 [] (.both 15377567 .L)))))))))))))))))) (window7
    (window9 (.B 1153183 (window10 (.B 1281463 (window25 (.W 4194271 [5, 11, 13, 41] (.B 4194271 (.W
    8388541 [3, 5, 17, 19, 29, 73] (.W 16777081 [5, 7, 11, 13, 23, 47, 113, 1447] .L)) (.W 8388541
    [3, 5, 17, 19, 29, 73, 1873] (.W 16777081 [3, 5, 7, 11, 13, 23, 47, 113, 1447] .L))))) (window25
    (.W 3844391 [3, 5, 11, 13] (.B 3844391 (window33 certificate46) (window33 (.B 4194271 (.W
    8388541 [3, 5, 19, 29, 73, 131] .L) (.W 8388541 [3, 5, 19, 29, 73, 131, 1873] .L))))))))
    (window10 (.B 1281463 (window25 (.W 4194271 [5, 11, 13, 17, 41] (.B 4194271 (.W 8388541 [3, 5,
    17, 29, 73, 113] .L) (.W 8388541 [3, 5, 17, 29, 73, 113, 1873] .L)))) (window25 (.W 3844391 [3,
    5, 11, 13, 17] (.B 3844391 (window33 (.both 4194271 (window39 .L))) (window33 (.B 4194271 (.W
    8388541 [3, 5, 29, 73, 113, 131] .L) (.W 8388541 [3, 5, 29, 73, 113, 131, 1873] .L)))))))))))))
    (window4 (.B 524287 (window7 (.B 1048573 (window9 (.B 1153183 (window10 (.B 1281463 (window22
    (.W 4194271 [3, 5, 7, 11, 13] (.B 4194271 (.W 6291437 [3, 17, 73] (.B 6291437 (.W 12582873 [3,
    7, 13, 47, 137] (.W 25165745 [3, 113] (.W 33554167 [3, 19, 761] (.B 33554167 (.W 67108333 [3, 5,
    31, 61] (.W 134216665 [3, 11, 17, 41] .L)) (.W 67108333 [3, 5, 31, 61] (.W 134216665 [3, 11, 41]
    .L)))))) (.W 12582873 [3, 5, 7, 11, 13, 17, 19, 23, 47, 137] (.W 25165745 [3, 5, 11, 113] (.W
    33554167 [3, 13, 17, 19, 97, 761] (.B 33554167 (.W 49938431 [5, 31] (.B 49938431 (.W 99876861
    [3, 17] .L) (.W 99876861 [3, 5, 17, 23, 53, 61, 83, 7669, 10357] .L))) (.W 49938431 [5, 31]
    (.both 49938431 .L)))))))) (.W 6291437 [3, 17, 73, 1873] (.B 6291437 (.W 12582873 [3, 7, 13, 47,
    137] (.W 25165745 [3, 71, 113] (.W 33292033 [19] (.B 33292033 (.W 66584065 [3, 5, 31, 761] .L)
    (.W 66584065 [3, 5, 31, 61, 761] .L))))) (.W 12582873 [3, 5, 7, 11, 13, 17, 19, 23, 47, 137] (.W
    25165745 [3, 5, 11, 71, 113, 233] (.W 33292033 [13, 17, 19, 97] (.both 33292033 .L)))))))))
    (window22 (.W 3844391 [3, 7, 11, 13] (.B 3844391 (window31 (.B 4194271 (.W 8388541 [3, 137] (.W
    15377563 [7, 13, 47] (.both 15377563 (.W 30755125 [3, 113] .L)))) (.W 8388541 [3, 137] (.W
    15377563 [3, 7, 13, 47] (.both 15377563 .L))))) (window31 (.B 4194271 (.W 6291437 [3, 5, 17, 73]
    (.B 6291437 (.W 12582873 [3, 7, 13, 47, 137] (.W 25165745 [3, 79, 113] .L)) (.W 12582873 [3, 5,
    7, 11, 13, 19, 23, 47, 131, 137] (.W 15377567 [5, 11] (.B 15377567 .L (.W 30755133 [3, 5, 13,
    17, 19, 79, 113] .L)))))) (.W 6291437 [3, 5, 17, 73, 1873] (.B 6291437 (.W 12582873 [3, 13, 47,
    137] (.W 25165745 [3, 71, 79, 113] .L)) (.W 12582873 [3, 5, 7, 11, 13, 19, 23, 47, 131, 137] (.W
    15377567 [5, 11] (.both 15377567 .L)))))))))))) (window10 (.B 1281463 (window22 (.W 4194271 [3,
    5, 7, 11, 13, 17] (.B 4194271 (.W 6291437 [3, 5, 17, 73] (.B 6291437 (.W 12582873 [3, 7, 11, 47,
    137] (.W 25165745 [3, 7, 113] .L)) (.W 12582873 [3, 5, 7, 11, 17, 23, 47, 113, 137] (.W 13838207
    [5, 11] (.B 13838207 (.W 27676413 [3, 113] .L) (.W 27676413 [3, 5, 7, 13, 19, 59, 113] .L))))))
    (.W 6291437 [3, 5, 17, 73, 1873] (.B 6291437 (.W 12582873 [3, 7, 11, 47, 137] .L) (.W 12582873
    [3, 5, 7, 11, 17, 23, 47, 113, 137] .L)))))) (window22 (.W 3844391 [3, 7, 11, 13, 17] (.B
    3844391 (window31 (.B 4194271 (window40 (.W 15377563 [3, 7, 11, 47] (.both 15377563 .L)))
    (window40 .L))) (window31 (.B 4194271 (.W 6291437 [3, 5, 17, 73] (.B 6291437 (.W 12582873 [3, 7,
    11, 47, 137] .L) (.W 12582873 [3, 5, 7, 11, 23, 47, 113, 131, 137] .L))) (.W 6291437 [3, 5, 17,
    73, 1873] (.B 6291437 (.W 12582873 [3, 11, 47, 137] .L) (.W 12582873 [3, 5, 7, 11, 23, 47, 113,
    131, 137] .L)))))))))))) (window9 (.B 1153183 (window10 (.B 1281463 (window22 (.W 3145721 [5, 7,
    11] (.B 3145721 (window31 (.both 4194271 (.W 8388541 [3, 137] (.W 16777081 [3, 7, 13, 19, 47,
    113] .L)))) (.W 4194271 [3, 5, 13] (.B 4194271 (.W 8388541 [3, 5, 17, 19, 23, 73, 137] (.W
    16777081 [3, 5, 7, 11, 13, 23, 47, 113] .L)) (.W 8388541 [3, 5, 17, 19, 23, 73, 137, 1873] (.W
    16777081 [3, 5, 7, 11, 13, 23, 47, 113] .L))))))) (window22 (.W 3145721 [3, 7, 11] (.B 3145721
    (window31 (.B 4194271 (window40 (.W 16777081 [3, 7, 13, 19, 47, 113] .L)) (window40 .L))) (.W
    3844391 [13] (.B 3844391 (window31 (.B 4194271 (window40 (.W 15377563 [3, 7, 13, 47] (.both
    15377563 .L))) (window40 .L))) (window31 (.B 4194271 (.W 8388541 [3, 5, 17, 19, 23, 73, 131,
    137] (.W 15377567 [3, 5, 7, 11, 13, 23, 47] (.both 15377567 .L))) (.W 8388541 [3, 5, 17, 19, 23,
    73, 131, 137, 1873] .L)))))))))) (window10 (.B 1281463 (window22 (.W 3145721 [5, 7, 11] (.B
    3145721 (window31 (.B 4194271 (window40 (.W 16777081 [3, 7, 11, 19, 47, 113] .L)) (window40
    .L))) (.W 4194271 [3, 5, 13, 17] (.B 4194271 (.W 8388541 [3, 5, 17, 23, 73, 113, 137] .L) (.W
    8388541 [3, 5, 17, 23, 73, 113, 137, 1873] .L)))))) (window22 (.W 3145721 [3, 7, 11] (.B 3145721
    (window31 (.both 4194271 (window40 .L))) (.W 3844391 [13, 17] (.B 3844391 (window31 (.both
    4194271 (window40 .L))) (window31 (.B 4194271 (.W 8388541 [3, 5, 17, 23, 73, 113, 131, 137] .L)
    (.W 8388541 [3, 5, 17, 23, 73, 113, 131, 137, 1873] .L)))))))))))))) (window7 (window9 (.B
    1153183 (window10 (.B 1281463 (window22 (.W 4194271 [3, 5, 7, 11, 13] (.B 4194271 (.W 8388541
    [3, 5, 17, 19, 73, 137] .L) (.W 8388541 [3, 5, 17, 19, 73, 137, 1873] .L)))) (window22 (.W
    3844391 [3, 7, 11, 13] (.both 3844391 .L))))) (window10 (.B 1281463 (window22 (.W 4194271 [3, 5,
    7, 11, 13, 17] certificate89)) (window22 (.W 3844391 [3, 7, 11, 13, 17] (.both 3844391
    .L)))))))))))) (.W 524221 [3, 5, 11] (window4 (.B 524287 (.W 1048447 [3, 17] (.B 1048447
    (window8 (.B 1048573 (window9 (.B 1153183 (window10 (.B 1281463 (window14 (.B 2096893 (window30
    (.W 4194271 [5] (.B 4194271 (.W 6291437 [3, 73] (.B 6291437 .L (.W 12581357 [3, 5, 7, 13, 17,
    19, 23, 47] (.both 12581357 .L)))) (.W 6291437 [3, 73, 1873] (.both 6291437 .L))))) (window30
    (.W 4194271 [3] (.both 4194271 (.W 6290681 [3, 73] (.both 6290681 .L))))))) (window14 (.B
    2096893 (.W 3844391 [3, 5, 7, 11, 13] (.B 3844391 (.W 4194271 [5] certificate46) certificate11))
    (.W 3844391 [3, 5, 7, 11, 13] (.B 3844391 (window31 (.B 4194271 (window39 .L) .L)) (window31
    (.both 4194271 (.W 6290681 [3, 5, 73] (.both 6290681 .L)))))))))) (window10 (.B 1281463
    (window14 (.B 2096893 (.W 4193785 [3, 5, 7, 11, 13, 17] certificate11) (.W 4193785 [3, 5, 7, 11,
    13, 17] .L))) (window14 (.B 2096893 (.W 3844391 [3, 5, 7, 11, 13, 17] (.B 3844391 .L (.W 4194271
    [5] certificate89))) (.W 3844391 [3, 5, 7, 11, 13, 17] (.both 3844391 .L)))))))) (window9 (.B
    1153183 (window10 (.B 1281463 (window14 (.B 2096893 (window27 (.B 3145721 (.W 4194271 [5]
    certificate46) (.W 4194271 [5, 13] (.B 4194271 (.W 8388541 [3, 5, 17, 19, 23, 73] .L) (.W
    8388541 [3, 5, 17, 19, 23, 73, 1873] .L))))) (window27 (.B 3145721 (window31 certificate89) (.W
    4194271 [3, 5, 13] (.B 4194271 (.W 6290681 [3, 5, 73] (.both 6290681 .L)) .L)))))) (window14 (.B
    2096893 (window27 (.B 3145721 (.W 4194271 [5] certificate89) (.W 3844391 [13] (.both 3844391
    .L)))) (window27 (.B 3145721 (window31 certificate89) (.W 3844391 [13] (.both 3844391 .L))))))))
    (window10 (.B 1281463 (window14 (.B 2096893 (window27 (.B 3145721 (.W 4194271 [5] certificate89)
    (.W 4194271 [5, 13, 17] certificate89))) (window27 (.B 3145721 (window31 certificate89) (.W
    4194271 [3, 5, 13, 17] certificate89))))) (window14 (.B 2096893 (.W 3145721 [3, 7, 11] (.B
    3145721 .L (.W 3844391 [13, 17] (.both 3844391 .L)))) (.W 3145721 [3, 7, 11] (.both 3145721
    .L)))))))))) (window8 (.B 1048573 (window9 (.B 1153183 (window10 (.B 1281463 (window23 (.W
    4194271 [3, 5, 7, 11, 13, 61] (.B 4194271 (.W 6291437 [3, 13, 73, 829] (.both 6291437 .L)) .L)))
    (window23 (.W 3844391 [3, 11, 13, 61] (.both 3844391 .L))))) (window10 (.B 1281463 (window23 (.W
    4194271 [3, 5, 7, 11, 13, 17, 61] certificate89)) (window23 (.W 3844391 [3, 11, 13, 17, 61]
    (.both 3844391 .L))))))) (window9 (.B 1153183 (window10 (.B 1281463 (window23 (.W 3145721 [5,
    11, 61] (.B 3145721 (.W 4194271 [3, 5, 7] certificate89) (.W 4194271 [3, 5, 7, 13]
    certificate89)))) (window23 (.W 3145721 [3, 11, 61] (.both 3145721 .L))))) (window10 (.B 1281463
    (window23 (.W 3145721 [5, 11, 61] (.both 3145721 .L))) (window23 (.W 3145721 [3, 11, 61] (.both
    3145721 .L))))))))))) (.W 1048447 [3, 17] (.B 1048447 (.W 1153183 [3, 13] (.B 1153183 (window10
    (.B 1281463 (window14 (.both 2096893 (window30 .L))) (window14 (.both 2096893 (.W 3844391 [3, 5,
    7, 11, 13] (.both 3844391 .L)))))) (window10 (.B 1281463 (window14 (.both 2096893 (.W 4193785
    [3, 5, 7, 11, 13, 17] .L))) (window14 (.B 2096893 (.W 3844391 [3, 7, 11, 13, 17] (.both 3844391
    .L)) .L)))))) (.W 1153183 [3, 13] (.both 1153183 (window10 (.both 1281463 (window23
    .L)))))))))))) (.W 262111 [5] (.B 262111 (.W 524221 [3, 5, 11] (.B 524221 (window4 (.B 524287
    (window6 (.B 1048573 (window9 (.B 1153183 (window16 (.W 2562943 [5] (.both 2562943 (.W 4194271
    [5, 11, 13, 41] certificate89)))) (window16 (.W 2562943 [3] (.both 2562943 (.W 4194271 [5, 11,
    13, 17, 41] certificate89)))))) (window9 (.B 1153183 (window16 (.W 2562943 [5] (.both 2562943
    (.W 3145721 [5, 11] (.both 3145721 .L))))) (window16 (.W 2562943 [3] (.both 2562943 .L)))))))
    (window6 (window9 (.both 1153183 (window16 .L)))))) (window4 (.B 524287 (window6 (.B 1048573
    (window9 (.B 1153183 (.W 2306365 [3, 5, 7, 13, 71] (.W 2562943 [5] (.both 2562943 .L))) (.W
    2306365 [3, 5, 7, 13, 71] .L))) (window9 (.both 1153183 (.W 2306365 [3, 5, 7, 13, 71] .L)))))
    (window6 (window9 (.both 1153183 (.W 2306365 [3, 5, 7, 13, 71] .L)))))))) (.W 524221 [3, 5, 11]
    (window4 (.B 524287 (.W 1048447 [3, 5, 17] (.B 1048447 (window8 (.both 1048573 certificate12))
    (window8 (.both 1048573 (window9 (.both 1153183 (.W 2306365 [3, 5, 7, 23, 71] .L))))))) (.W
    1048447 [3, 5, 17] (.B 1048447 (.W 1153183 [3, 13] (.B 1153183 (window14 (.both 2096893 .L))
    .L)) (.W 1153183 [3, 13] (.both 1153183 .L))))))))))) (.W 160183 [3] (.B 160183 (.W 262111 [5]
    (.B 262111 (window2 (.B 524221 (window3 (.B 524287 (.W 1048573 [3, 17] (.both 1048573
    certificate1)) (.W 1048573 [3, 17] certificate1))) (window3 (.B 524287 (.W 1048573 [3, 17]
    (.both 1048573 certificate2)) (.W 1048573 [3, 17] (window9 (.B 1153183 (window10 (.both 1281463
    .L)) .L))))))) (window2 (window4 (.B 524287 (.W 1048447 [3, 17] (.B 1048447 (.W 1048573 [] (.B
    1048573 (window9 (.B 1153183 (window10 (.both 1281463 certificate70)) (window10 (.B 1281463
    certificate70 .L)))) (window9 (.B 1153183 (window10 (.B 1281463 certificate70 .L)) (window10
    (.both 1281463 .L)))))) (.W 1048573 [] (.B 1048573 (window9 (.B 1153183 (window10 (.B 1281463
    (window23 .L) .L)) (window10 (.both 1281463 .L)))) (window9 (.B 1153183 (window10 (.both 1281463
    .L)) .L)))))) certificate64))))) (.W 262111 [5] (.B 262111 (window2 (.B 524221 (window3 (.B
    524287 (.W 1048573 [3, 5, 17] (.B 1048573 (window9 (.B 1153183 (window16 .L) .L)) (window9
    (.both 1153183 .L)))) (.W 1048573 [3, 5, 17] .L))) (window3 (.both 524287 (.W 1048573 [3, 5, 17]
    .L))))) (window2 (window4 (.both 524287 (.W 1048447 [3, 5, 17] (.both 1048447 .L)))))))))))
    [36037, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [72073, 16381, 15583, 9397, 73, 5] 72073 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk7 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [36037, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [16381, 15583, 9397, 73, 5] 72073) : False := by
  by_cases hp : 72073 ∈ P
  · exact frontierChunk5 C (incl hs hp (by decide))
  · exact frontierChunk6 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk8 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [36037, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [16381, 15583, 9397, 73, 5] 36037) : False := by
  exact frontierChunk7 C (extend (F := [3, 5, 7]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk9 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [160183, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 160183) : False := by
  exact sound C
    .U
    [160183, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 160183 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk10 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [262111, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [160183, 36037, 16381, 15583, 9397, 73, 5] 262111) : False := by
  exact sound C
    .U
    [262111, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [160183, 36037, 16381, 15583, 9397, 73, 5] 262111 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk11 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [1048447, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 1048447) : False := by
  exact sound C
    (window8 (.B 1048573 .U (.W 2096893 [3, 7, 59, 71, 1109] (.B 2096893 .U (window19 (.B 2405791 .U
    (window26 (.B 2562943 .U (.W 3145721 [11, 113] (.B 3145721 .U (.W 4194271 [3, 5, 7, 13, 67] (.B
    4194271 .U (window38 (.B 6290681 .U (.W 9623167 [3, 5, 23, 47, 1873] (.B 9623167 (.W 16777183
    [3, 5, 7, 11, 19, 31, 47, 71] (.B 16777183 .U (.W 19502401 [3, 1259] (.B 19502401 .U (.W
    30755327 [3, 5, 11, 19, 113, 233] (.B 30755327 (.W 61510653 [3, 29, 31] (.W 67108351 [3, 83] (.B
    67108351 .U (.W 123021307 [3, 5] (.B 123021307 (.W 246042613 [3, 5, 7, 349] (.W 492085225 [3, 5,
    7, 11, 29, 239] (.W 984170449 [3, 5, 7, 233] (.W 1968340897 [3, 5, 7, 19, 8941] (.W 2042610463
    [3] (.B 2042610463 (window104 (.both 2147483647 (.W 4294967293 [3, 5, 17, 59] .L))) (.W
    2147483647 [3, 5, 19] (.both 2147483647 (window114 .L))))))))) (.W 246042613 [3, 5, 7, 349] (.W
    492085225 [3, 5, 7, 11, 29] (.W 984170449 [3, 5, 7, 11, 233] (.W 1968340897 [3, 5, 7, 19, 8941]
    .L))))))))) (.W 41007103 [3, 29, 31] (.B 41007103 (.W 67108351 [3, 5, 13, 19, 83, 97, 163, 7669]
    (.B 67108351 (.W 134216701 [3, 5, 17, 139, 17291] (.W 230956007 [3, 7, 29, 31, 1223, 1319, 4219]
    (.B 230956007 (.W 461912013 [3, 5, 7, 307] (window94 (.B 536866807 (window100 (.W 2147467225 [3,
    5, 19, 29] (window103 (.B 2147483647 (window114 (.W 8170488607 [3, 7, 9241] (.B 8170488607 (.W
    8588877823 [] (.both 8588877823 (.W 17177755645 [3, 7, 11, 31189] (.W 34355511289 [3, 5, 59]
    .L)))) (.W 8588877823 [3] (.B 8588877823 (.W 17177755645 [3, 7, 31189] (.W 34355511289 [3, 5, 7,
    59] .L)) (.W 17177755645 [3, 7, 61, 31189] (.W 34355511289 [3, 5, 7, 59] .L))))))) (window114
    (.W 8170488607 [3, 7] (.B 8170488607 (.W 8588877823 [] (.both 8588877823 (.W 17177755645 [3, 7,
    11, 31189] .L))) (.W 8588877823 [3] (.B 8588877823 (.W 17177755645 [3, 7, 31189] .L) (.W
    17177755645 [3, 7, 61, 31189] .L)))))))))) (window100 (.W 2147467225 [3, 5, 19] (.W 2147483647
    [3, 7] (.B 2147483647 (window114 (.W 8170488607 [3, 7, 9241] certificate90)) (window114 (.W
    8170488607 [3, 7] certificate90))))))))) (.W 246042617 [] (.B 246042617 (.W 492085233 [3, 5, 7,
    29] (window94 (.B 536866807 (window100 (.W 2147467225 [3, 5, 19, 29] (window103 (.B 2147483647
    (.W 4294967293 [3, 5, 17, 41, 59] (.W 8170488607 [3, 7, 9241] (.B 8170488607 (.W 8588877823 []
    (.B 8588877823 (.W 17177755645 [3, 7, 11, 29] (.W 34355511289 [3, 5, 59] .L)) (.W 17177755645
    [3, 7, 11, 29] .L))) (.W 8588877823 [3] (.B 8588877823 (.W 17177755645 [3, 7, 29] (.W
    34355511289 [3, 5, 7, 59] .L)) (.W 17177755645 [3, 7, 29, 61] .L)))))) (.W 4294967293 [3, 5, 17,
    41, 59] (.W 8170488607 [3, 7] (.B 8170488607 (.W 8588877823 [] (.both 8588877823 (.W 17177755645
    [3, 7, 11, 29] .L))) (.W 8588877823 [3] (.B 8588877823 (.W 17177755645 [3, 7, 29] .L) (.W
    17177755645 [3, 7, 29, 61] .L)))))))))) (window100 (.W 2147467225 [3, 5, 19] (.W 2147483647 [3,
    7] (.B 2147483647 (.W 4294967293 [3, 5, 17, 41, 59] (.W 8170488607 [3, 7, 9241] certificate90))
    (.W 4294967293 [3, 5, 17, 41, 59] (.W 8170488607 [3, 7] certificate90))))))))) (.W 402603647 [3,
    5, 7, 29, 31, 307] (.B 402603647 (window94 (.B 536866807 (.W 1073733613 [3, 19, 233] (.W
    2147467225 [3, 5, 19, 29, 137] (window103 (.B 2147483647 (.W 4294967293 [3, 5, 59] (.W
    8170488607 [3, 7, 3109, 9241] certificate90)) (.W 4294967293 [3, 5, 59] (.W 8170488607 [3, 7,
    3109] certificate90)))))) (.W 1073733613 [3, 19, 233] (.W 2147467225 [3, 5, 19, 137] (.W
    2147483647 [3, 7] (.both 2147483647 (.W 4294967293 [3, 5, 59] .L))))))) (.W 536866807 [3, 5, 7,
    3149] (.B 536866807 (.W 805304831 [3, 5, 37, 233] (.B 805304831 (.W 1610609661 [3, 5, 7, 19, 29]
    (window104 (.B 2147483647 (.W 4294967293 [3, 5, 7, 17] (.W 8588877823 [3, 7, 9241] (.both
    8588877823 .L))) (.W 4294967293 [3, 5, 7, 17] .L)))) (.W 1531966613 [3, 5, 7, 13, 19, 29, 677,
    51349] (.B 1531966613 (window104 certificate45) (.W 2147483647 [3, 5, 13, 19, 23, 157, 3929] (.B
    2147483647 (.W 3063933227 [3, 43] (.B 3063933227 (.W 6127866453 [3, 5, 7, 9241] .L) (.W
    3221219327 [11, 43, 691] (.B 3221219327 (.W 6442438653 [3, 5, 7, 17, 9241] .L) (.W 3936681887
    [23, 431] (.both 3936681887 .L)))))) (.W 3063933227 [3, 43] (.B 3063933227 .L (.W 3221219327
    [11, 43, 691] (.both 3221219327 .L)))))))))) (.W 805300211 [3, 5, 37, 233] (.B 805300211 (.W
    1610600421 [3, 5, 7, 19] (.W 2147483647 [3, 5, 19] (.both 2147483647 (.W 4294967293 [3, 5, 7,
    17, 59] .L)))) (.W 805304831 [] (.B 805304831 (.W 1610609661 [3, 5, 7, 19] (.W 2147483647 [3, 5,
    7] (.both 2147483647 (.W 4294967293 [3, 5, 7, 17] .L)))) (.W 1531966613 [3, 5, 7, 13, 19, 677,
    51349] (.B 1531966613 (.W 2147483647 [5, 7] (.B 2147483647 (.W 4294967293 [3] .L) .L)) (.W
    2147483647 [3, 5, 7, 13, 19, 23, 71, 157, 3929] (.both 2147483647 (.W 3063933227 [3, 43] (.both
    3063933227 .L))))))))))))))))))) (.W 134216701 [3, 5, 7, 17, 139, 349, 17291] (.W 230956007 [3,
    5, 7, 29, 1223, 1319, 4219] (.B 230956007 (.W 461912013 [3, 5, 7, 11, 307] (.W 923824025 [3, 5,
    7, 233] .L)) (.W 246042617 [] (.B 246042617 (.W 492085233 [3, 5, 7, 11, 29] (.W 984170465 [3, 5,
    7, 233] .L)) (.W 402603647 [3, 5, 7, 11, 29, 31, 307, 14821] (.B 402603647 (.W 805207293 [3, 5,
    7, 233] .L) (.W 402650111 [] (.B 402650111 (.W 805300221 [3, 7, 233] .L) (.W 805300221 [3, 5, 7,
    37, 233, 3149, 4297] .L)))))))))))) (.W 67108351 [3, 5, 13, 19, 83, 97, 163, 7669] (.B 67108351
    (.W 117014411 [3, 5, 13, 17, 139, 17291] (.B 117014411 (.W 234028821 [3, 5, 7, 31] (.W 468057641
    [3, 7, 29] (.W 468057643 [] (.B 468057643 certificate27 (.W 536866807 [7] (.both 536866807 (.W
    1073733613 [3, 233] .L))))))) (.W 230956007 [3, 5, 7, 29, 31, 1223, 1319, 4219] (.B 230956007
    (.W 461912013 [3, 5, 7, 251] (window94 (.both 536866807 (.W 1073733613 [3, 7, 19, 23, 233]
    .L)))) (.W 402603647 [3, 5, 7, 29, 31, 251, 839] (.B 402603647 (window94 (.both 536866807 (.W
    1073733613 [3, 19, 23, 233] .L))) (.W 536866807 [3, 5, 7, 17, 19, 3149] (.B 536866807 (.W
    805304831 [3, 5, 23, 37, 233] (.both 805304831 .L)) (.W 805300211 [3, 5, 23, 37, 233] (.both
    805300211 .L)))))))))) (.W 117014411 [3, 5, 7, 13, 17, 139, 17291] (.B 117014411 (.W 234028821
    [3, 5, 7] (.W 468057641 [3, 7, 11, 29] .L)) (.W 230956007 [3, 5, 7, 29, 349, 1223, 1319, 4219]
    (.B 230956007 (.W 461912013 [3, 5, 7, 11, 251] .L) (.W 402603647 [3, 5, 7, 11, 29, 31, 251, 839,
    14821] (.both 402603647 .L)))))))))))))))) (.W 16777183 [3, 5, 7, 11, 17, 19, 31, 47, 71] (.B
    16777183 (window61 (.B 19502401 (.W 39004801 [3, 5, 7, 13, 19, 29, 31, 113, 233] (.W 67108351
    [3, 5, 11, 97, 2671, 7669] (.B 67108351 (.W 100663097 [3, 17291] (.B 100663097 (.W 156019207 [5,
    7, 13, 31] (.B 156019207 (.W 312038413 [3] (.W 536866807 [7, 41, 43] (.B 536866807 (.W
    1073733613 [3, 11, 233] (.W 2147467225 [3, 5, 29, 197] .L)) (.W 1073733613 [3, 11, 233] (.W
    2147467225 [3, 5, 197] .L))))) (.W 312038413 [3] (.W 536866807 [3, 7, 43] (.both 536866807 (.W
    1073733613 [3, 7, 11, 233] .L)))))) (.W 156019207 [5, 7, 13, 19, 31] (.B 156019207 (.W 312038413
    [3, 5, 59, 1223, 1319] (.W 402603647 [41] (.B 402603647 (.W 536866807 [] (.both 536866807 (.W
    1073733613 [3, 5, 11, 233] .L))) (.W 536866807 [5, 7, 43, 2551, 3149] (.B 536866807 (.W
    936115241 [3, 5, 11, 113, 167, 233, 51349] (.B 936115241 .L (.W 1872230481 [3, 5, 7, 29, 3929]
    .L))) (.W 805300211 [3, 5, 11, 233] (.B 805300211 (.W 1610600421 [3, 5] .L) (.W 936115241 [113,
    167, 51349] (.both 936115241 .L))))))))) (.W 312038413 [3, 5, 29, 59, 1223, 1319] (.W 402603647
    [3] (.B 402603647 (.W 536866807 [] (.both 536866807 (.W 1073733613 [3, 5, 7, 11, 233] .L))) (.W
    536866807 [5, 7, 11, 43, 2551, 3149] (.B 536866807 (.W 936115247 [5, 7, 11, 113, 167, 233,
    51349] (.both 936115247 .L)) (.W 805300211 [5, 7, 11, 233] (.both 805300211 .L))))))))))) (.W
    100663097 [3, 7, 17291] (.B 100663097 (.W 156019207 [3, 5, 7, 13] (.B 156019207 (.W 312038413
    [3, 11] (.W 624076825 [3, 7, 11, 41, 43, 233] .L)) (.W 312038413 [3, 11] (.W 624076825 [3, 7,
    11, 43, 233] .L)))) (.W 156019207 [3, 5, 7, 13, 19] (.B 156019207 (.W 312038413 [3, 5, 11, 59,
    1223, 1319] (.W 402603647 [41] (.B 402603647 (.W 805207293 [3, 5, 11, 233] .L) (.W 402650111 []
    (.B 402650111 (.W 805300221 [3, 5, 7, 11, 233] .L) (.W 805300221 [3, 5, 7, 11, 43, 233, 2551,
    3149] .L)))))) (.W 312038413 [3, 5, 11, 29, 59, 1223, 1319] (.W 402603647 [3] (.both 402603647
    .L)))))))))) (.W 30755327 [3, 11, 13, 19, 113, 233] (.B 30755327 (.W 61510653 [3, 5, 7, 29, 31]
    (.W 67108351 [3, 83] (.B 67108351 (.W 123021307 [3, 7] (.B 123021307 (.W 246042613 [3, 5, 7, 13,
    19, 31] (.W 492085225 [3, 5, 239] .L)) (.W 246042613 [3, 5, 7, 13, 19, 31] (.W 492085225 [3, 5]
    .L)))) (.W 123021307 [3, 7] (.B 123021307 (.W 246042613 [3, 5, 7, 13, 19, 349] (.W 492085225 [3,
    5, 11, 239] .L)) (.W 246042613 [3, 5, 7, 13, 19, 349] (.W 492085225 [3, 5, 11] .L))))))) (.W
    41007103 [3, 5, 7, 29, 31] (.B 41007103 (.W 67108351 [3, 5, 13, 83, 97, 2671, 7669] (.B 67108351
    (.W 100663097 [3, 5, 7, 17291] (.B 100663097 (.W 201326193 [3, 5, 7, 13, 31] (.W 402652385 [3,
    5, 307] .L)) (.W 201326193 [3, 5, 7, 13, 19, 31, 1319, 4219] (.W 246042617 [5, 59, 1223, 11287]
    (.B 246042617 (.W 492085233 [3, 5] .L) (.W 402603647 [3, 5, 31, 307] (.both 402603647 .L)))))))
    (.W 100663097 [3, 5, 7, 17291] (.B 100663097 (.W 201326193 [3, 5, 7, 13, 349] (.W 402652385 [3,
    5, 11, 307] .L)) (.W 201326193 [3, 5, 7, 13, 19, 349, 1319, 4219] (.W 246042617 [5, 59, 1223,
    11287] (.B 246042617 (.W 492085233 [3, 5, 11] .L) (.W 402603647 [3, 5, 11, 31, 307, 14821]
    (.both 402603647 .L))))))))) (.W 67108351 [3, 5, 13, 83, 97, 2671, 7669] (.B 67108351 (.W
    100663097 [3, 5, 7, 13, 17291] (.B 100663097 (.W 201326193 [3, 5, 7, 13, 31] (.W 402652385 [3,
    5, 251] .L)) (.W 117014411 [5] (.B 117014411 (.W 234028821 [5, 7, 13, 19, 31] .L) (.W 234028821
    [3, 5, 7, 13, 19, 31, 59, 1223, 1319, 4219, 11287] (.W 402603647 [3, 5, 7, 31, 251, 839] (.both
    402603647 .L))))))) (.W 100663097 [3, 5, 7, 13, 17291] (.B 100663097 (.W 201326193 [3, 5, 7, 13,
    349] .L) (.W 117014411 [5] (.B 117014411 (.W 234028821 [3, 5, 7, 13, 19] .L) (.W 234028821 [3,
    5, 7, 13, 19, 59, 349, 1223, 1319, 4219, 11287] .L))))))))))))) (window61 (.B 19502401 (.W
    39004801 [3, 5, 7, 13, 19, 29, 31, 113, 233] (.W 67108351 [3, 5, 11, 19, 97, 2671, 7669] (.B
    67108351 (.W 134216701 [3, 5, 17, 17291] (.W 156019207 [3, 7, 13, 31] (.both 156019207 (.W
    312038413 [3, 7, 29, 59, 1223, 1319] .L)))) (.W 134216701 [3, 5, 7, 17, 17291] (.W 156019207 [3,
    7, 13] (.both 156019207 (.W 312038413 [3, 5, 7, 11, 29, 59, 1223, 1319] .L))))))) (.W 30755327
    [3, 5, 11, 13, 19, 113, 233] (.B 30755327 (.W 61510653 [3, 7, 29, 31] (.W 67108351 [3, 83] (.B
    67108351 (.W 123021307 [3, 5, 7] (.both 123021307 (.W 246042613 [3, 5, 7, 13, 31] .L))) (.W
    123021307 [3, 5, 7] (.both 123021307 (.W 246042613 [3, 5, 7, 13, 349] .L)))))) (.W 41007103 [3,
    7, 29, 31] (.B 41007103 (.W 67108351 [3, 5, 13, 19, 83, 97, 2671, 7669] (.B 67108351 (.W
    134216701 [3, 5, 7, 17, 17291] (.W 246042617 [3, 7, 13, 29, 31, 59, 1223, 1319, 4219, 11287]
    (.both 246042617 .L))) (.W 134216701 [3, 5, 7, 17, 349, 17291] (.W 246042617 [3, 5, 7, 13, 29,
    59, 1223, 1319, 4219, 11287] (.both 246042617 .L))))) (.W 67108351 [3, 5, 13, 19, 83, 97, 2671,
    7669] (.B 67108351 (.W 117014411 [3, 5, 7, 13, 17, 17291] (.B 117014411 .L (.W 234028821 [3, 5,
    7, 13, 29, 31, 59, 1223, 1319, 4219, 11287] .L))) (.W 117014411 [3, 5, 7, 13, 17, 17291] (.B
    117014411 .L (.W 234028821 [3, 5, 7, 13, 29, 59, 349, 1223, 1319, 4219, 11287]
    .L)))))))))))))))))))))))))))))
    [1048447, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 1048447 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk12 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [1048573, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 1048573) : False := by
  exact sound C
    (.W 2097145 [3, 7, 23, 59, 71, 1109] (.W 2405791 [5, 7] (.B 2405791 .U (window26 (.B 2562943 .U (.W
    4194271 [5, 7, 11, 13, 61, 67, 113] (.B 4194271 .U (.W 6291437 [3, 5, 13, 1873] (.B 6291437 .U
    (.W 9623167 [3, 5, 7, 23, 47] (.B 9623167 (.W 19246333 [3, 5, 7, 11, 31, 71, 1531] (.W 19502401
    [1259] (.B 19502401 .U (.W 30755327 [3, 11, 13, 19, 43, 233, 787] (.B 30755327 (.W 61510653 [3,
    5, 31] (.W 67108351 [3, 11, 83] (.B 67108351 .U (.W 123021307 [3, 5] (.B 123021307 (.W 246042613
    [3, 7, 11, 13, 349] (.W 492085225 [3, 5, 7, 11, 29, 239] (.W 984170449 [3, 5, 233] (.W
    1968340897 [3, 5, 7, 19, 8941] (.W 2042610463 [3, 14923] (.B 2042610463 (window101 (.both
    2147477503 certificate34)) (.W 2147205121 [3] (.B 2147205121 (.W 2147477503 [] (.B 2147477503
    (window102 (.both 2147483647 (.W 4294967293 [3, 5, 11, 17] .L))) (window102 (.both 2147483647
    (.W 4294967293 [3, 5, 11, 17, 19] .L))))) (window101 (.B 2147477503 (window102 (.both 2147483647
    (.W 4294967293 [3, 5, 13, 17, 33601] .L))) (window102 (.both 2147483647 (.W 4294967293 [3, 5,
    13, 17, 19, 33601] .L))))))))))))) (.W 246042613 [3, 7, 11, 13, 349] (.W 492085225 [3, 5, 7, 11,
    29] (.W 984170449 [3, 5, 11, 233] (.W 1968340897 [3, 5, 7, 19, 8941] .L))))))))) (window67 (.B
    41007103 (window69 (.B 47868203 (.W 67108351 [] (.B 67108351 .U (window85 (.W 191472811 [3, 7,
    13] (.B 191472811 .U (.W 382945621 [3, 11, 29, 307] (.W 765891241 [3, 5, 233] (.W 1531782481 [3,
    5, 11, 8941] (window101 (.B 2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 13, 4549]
    (.W 8589934585 [3, 7, 9241] (.W 17179869169 [3, 7, 29, 61, 163] (.W 34359738337 [3, 5] .L))))
    (.W 4294967293 [3, 5, 13, 4549] (.W 8589934585 [3, 7] (.W 17179869169 [3, 7, 29, 61, 163]
    .L))))) (window102 (.B 2147483647 (.W 4294967293 [3, 13, 4549] (window124 (.W 17179869169 [3, 7,
    61, 163] .L))) (.W 4294967293 [3, 13, 4549] (window121 (.W 17179869169 [3, 7, 61, 163]
    .L))))))))))))))) (.W 67108351 [3, 11, 13, 53, 83, 97, 163, 1201, 7669] (.B 67108351 (.W
    134216701 [3, 5, 11, 13, 19, 139, 6761] (.W 230956007 [3, 5, 7, 13, 31, 1223, 4219] (.B
    230956007 (.W 461912013 [3, 5, 7, 307] (window93 (.B 536866807 (window98 (.W 2147467225 [3, 5,
    29, 14923] (window101 (.B 2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 13, 33601]
    (window124 (.W 17179869169 [3, 7, 29, 59, 31189] (.W 34359738337 [3, 5, 7] (.W 68719476673 [3,
    5, 7, 11, 31, 283] .L))))) (.W 4294967293 [3, 5, 13, 33601] (window121 (.W 17179869169 [3, 7,
    29, 59, 31189] .L))))) (window102 (.B 2147483647 (window115 (window124 (.W 16340961631 [3, 7,
    31189] (.both 16340961631 (.W 32681923261 [3, 5, 7, 59] .L))))) (window115 (window121 (.W
    16340961631 [3, 7, 31189] (.both 16340961631 .L)))))))))) (window98 (.W 2147467225 [3, 5, 14923]
    (.W 2147477503 [7] (.B 2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 13, 33601]
    (window123 .L)) (.W 4294967293 [3, 5, 13, 33601] (window122 .L)))) (window102 (.B 2147483647
    (window115 (window123 .L)) (window115 (window122 .L))))))))))) (.W 246042617 [] (.B 246042617
    (.W 492085233 [3, 5, 7, 29] (window93 (.B 536866807 (window98 (.W 2147467225 [3, 5, 29, 14923]
    (window101 (.B 2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 41, 33601] (window124
    (.W 17179869169 [3, 7, 29, 59] (.W 34359738337 [3, 5, 7] .L)))) (.W 4294967293 [3, 5, 41, 33601]
    (window121 (.W 17179869169 [3, 7, 29, 59] .L))))) (window102 (.B 2147483647 (window117
    (window124 (.W 16340961631 [3, 7, 29] (.both 16340961631 .L)))) (window117 (window121 (.W
    16340961631 [3, 7, 29] (.both 16340961631 .L)))))))))) (window98 (.W 2147467225 [3, 5, 14923]
    (.W 2147477503 [7] (.B 2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 41, 33601]
    (window123 .L)) (.W 4294967293 [3, 5, 41, 33601] (window122 .L)))) (window102 (.B 2147483647
    (window117 (window123 .L)) (window117 (window122 .L))))))))))) (.W 492085233 [3, 5, 7, 29, 31,
    103, 307, 967, 3149, 5011] (window93 (.B 536866807 (window96 (.B 765891263 (.W 1531782525 [3, 5,
    29] (window101 (.both 2147477503 certificate3))) (.W 1531782525 [3, 5, 7, 11, 13, 19, 29, 37,
    47, 677, 51349] (.W 1610416127 [5, 11] (.B 1610416127 (window101 certificate5) (.W 2147477503
    [3, 5, 23, 157, 349, 14923] (.B 2147477503 (window102 (.B 2147483647 (.W 3936681887 [3, 5, 23,
    43, 431, 691] (.B 3936681887 (.W 7873363773 [3, 5, 7, 9241, 33601] .L) (.W 7873363773 [3, 5, 7,
    23, 79, 101, 127, 9241, 30431, 33601] .L))) certificate71)) (window102 (.both 2147483647
    certificate71))))))))) (window96 (.B 765891263 (.W 1531782525 [3, 5] (.W 2147477503 [3, 7] (.B
    2147477503 (window102 (.B 2147483647 (.W 3063565051 [3] (.B 3063565051 (.W 6127130101 [3, 5, 7,
    9241] .L) .L)) certificate72)) (window102 (.both 2147483647 certificate72))))) (.W 805300211
    [11, 37] (.B 805300211 (.W 1610600421 [3, 5, 7, 19] (.W 2147477503 [3, 14923] (.B 2147477503
    (window102 (.both 2147483647 (window113 .L))) (window102 (.both 2147483647 (.W 4294967293 [3, 5,
    7, 19, 33601] .L)))))) (.W 1610416127 [3, 5, 7, 11, 13, 19, 47, 677, 51349] (.B 1610416127 (.W
    2147477503 [3, 7] certificate5) (.W 2147477503 [3, 5, 7, 23, 71, 157, 349, 14923] (.both
    2147477503 certificate13)))))))))))))))) (.W 134216701 [3, 5, 7, 11, 13, 19, 139, 349, 6761] (.W
    230956007 [3, 5, 7, 13, 1223, 4219] (.B 230956007 (.W 461912013 [3, 5, 7, 11, 307] (.W 923824025
    [3, 5, 233] .L)) (.W 246042617 [] (.B 246042617 (.W 492085233 [3, 5, 7, 11, 29] (.W 984170465
    [3, 5, 233] .L)) (.W 402650111 [3, 5, 7, 11, 29, 31, 103, 307, 5011, 14821] (.B 402650111 (.W
    805300221 [3, 5, 233] .L) (.W 765891263 [3, 5, 233, 967, 3149] (.B 765891263 .L (.W 1531782525
    [3, 5, 7, 11, 13, 19, 37, 47, 677, 4297, 8941, 51349] .L)))))))))))))) (window69 (.B 47868203
    (.W 67108351 [] (.B 67108351 (window85 (.W 191472811 [3, 5, 7, 13, 31] (.B 191472811 (.W
    382945621 [3, 29] (.W 536866807 [17] (.B 536866807 (.W 1073733613 [3, 5, 23, 233] (.W 1531782487
    [3, 5, 29] (.B 1531782487 (window101 (.B 2147477503 (window102 (.B 2147483647 (window110 (.W
    8589934585 [3, 7, 9241] .L)) (window110 (.W 8589934585 [3, 7] .L)))) (window102 (.B 2147483647
    (window110 (window124 .L)) (window110 .L))))) (window101 (.B 2147477503 (window102 (.B
    2147483647 (window109 (.W 8589934585 [3, 7, 73, 9241] .L)) (window109 .L))) (window102 (.B
    2147483647 (window109 (.W 8589934585 [3, 5, 7, 73, 9241] .L)) (window109 .L)))))))) (.W
    1073733613 [3, 5, 23, 233] (.W 1531782487 [3, 5] (.B 1531782487 (.W 2147477503 [7] certificate4)
    (.W 2147477503 [7] (.both 2147477503 (window102 certificate45))))))))) (.W 382945621 [3, 29] (.W
    536866807 [3] (.B 536866807 (.W 1073733613 [3, 5, 11, 23, 233] (.W 2147467225 [3, 5, 29] .L))
    (.W 1073733613 [3, 5, 11, 23, 233] (.W 2147467225 [3, 5] .L)))))))) (window85 (.W 191472811 [3,
    5, 7, 13] (.B 191472811 (.W 382945621 [3, 11, 29] (.W 765891241 [3, 5, 17, 23, 233] .L)) (.W
    382945621 [3, 11, 29] (.W 765891241 [3, 5, 23, 233] .L))))))) (.W 67108351 [3, 5, 11, 13, 53,
    83, 97, 163, 1201, 7669] (.B 67108351 (.W 117014411 [3, 5, 13, 19, 139, 6761] (.B 117014411 (.W
    234028821 [3, 7, 13, 31] (.W 468057641 [3, 7, 29] (.W 468057643 [] (.both 468057643 (.W
    536866807 [3] certificate47))))) (.W 230956007 [3, 5, 7, 11, 13, 31, 1223, 4219] (.B 230956007
    (.W 461912013 [3, 5, 7, 251] (window93 (.both 536866807 (.W 1073733613 [3, 5, 7, 19, 23, 233]
    .L)))) (.W 461912013 [3, 5, 7, 29, 31, 103, 251, 839, 967, 3149, 5011] (.W 536866807 [3, 5, 17,
    19] (.both 536866807 (.W 765891263 [3, 5, 23, 233] (.both 765891263 .L))))))))) (.W 117014411
    [3, 5, 7, 13, 19, 139, 6761] (.B 117014411 (.W 234028821 [3, 7, 13] (.W 468057641 [3, 7, 11, 29]
    .L)) (.W 230956007 [3, 5, 7, 11, 13, 349, 1223, 4219] (.B 230956007 (.W 461912013 [3, 5, 7, 11,
    251] .L) (.W 402650111 [3, 5, 7, 11, 29, 31, 103, 251, 839, 5011, 14821] (.both 402650111
    .L))))))))))))))))) (.W 19246333 [3, 5, 7, 11, 17, 31, 71, 1531] (window61 (.B 19502401 (.W
    39004801 [3, 5, 7, 13, 19, 31, 233, 787] (.W 67108351 [11, 53, 97, 1201, 2671, 7669] (.B
    67108351 (.W 134216701 [3, 5, 19, 6761] (.W 156019207 [7, 13, 31] (.B 156019207 (.W 312038413
    [3, 5, 7, 59, 1223] .L) (.W 312038413 [3, 5, 7, 29, 59, 1223] .L)))) (.W 134216701 [3, 5, 7, 19,
    6761] (.W 156019207 [3, 7, 13] (.B 156019207 (.W 312038413 [3, 5, 7, 11, 59, 1223] .L) (.W
    312038413 [3, 5, 7, 11, 29, 59, 1223] .L))))))) (.W 30755327 [3, 11, 13, 19, 43, 233, 787] (.B
    30755327 (.W 61510653 [3, 5, 7, 31] (.W 67108351 [3, 11, 83] (.B 67108351 (.W 123021307 [3, 7]
    (.both 123021307 (.W 246042613 [3, 7, 11, 13, 31] .L))) (.W 123021307 [3, 7] (.both 123021307
    (.W 246042613 [3, 7, 11, 13, 349] .L)))))) (.W 41007103 [3, 5, 7, 31] (.B 41007103 (window69 (.B
    47868203 (.W 67108351 [] (.B 67108351 (window85 (.W 191472811 [3, 7, 13, 31] (.both 191472811
    .L))) (window85 .L))) (.W 67108351 [3, 11, 13, 53, 83, 97, 1201, 2671, 7669] (.B 67108351 (.W
    134216701 [3, 5, 7, 11, 13, 19, 6761] (.W 246042617 [3, 5, 7, 13, 31, 59, 1223, 4219, 11287]
    (.both 246042617 .L))) (.W 134216701 [3, 5, 7, 11, 13, 19, 349, 6761] (.W 246042617 [3, 5, 7,
    13, 59, 1223, 4219, 11287] (.both 246042617 .L))))))) (window69 (.B 47868203 (.W 67108351 []
    (.both 67108351 (.W 134216701 [3] .L))) (.W 67108351 [3, 5, 11, 13, 53, 83, 97, 1201, 2671,
    7669] (.B 67108351 (.W 117014411 [3, 5, 7, 13, 19, 6761] (.B 117014411 .L (.W 234028821 [3, 5,
    7, 11, 13, 31, 59, 1223, 4219, 11287] .L))) (.W 117014411 [3, 5, 7, 13, 19, 6761] (.B 117014411
    .L (.W 234028821 [3, 5, 7, 11, 13, 59, 349, 1223, 4219, 11287] .L)))))))))))))))))))))))))
    [1048573, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 1048573 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk13 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [2562943, 2405791, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2562943) : False := by
  exact sound C
    (.W 3145721 [11, 61, 113] (.B 3145721 .U (.W 4194271 [7, 13] (.B 4194271 (.W 4811581 [3, 5] (.B
    4811581 .U (.W 9623161 [3, 5, 7, 13, 23, 47] (window51 (.B 15377657 .U (.W 16777183 [3, 5, 1531]
    (.B 16777183 (.W 33554167 [3, 5, 7, 11, 19, 37, 43, 787, 2357] (.B 33554167 .U (.W 47868203 [3,
    5, 31] (.B 47868203 .U (.W 95736405 [3, 5, 7, 11, 13, 47, 83, 1201, 2707, 7669] (window84 (.B
    100663097 .U (.W 201326193 [3, 5, 7, 11, 13, 19, 37, 367, 4219] (.W 402652385 [3, 5, 7, 13, 17,
    31, 103, 1223, 3221, 5011] (.W 765891263 [3, 5, 7, 71, 233, 2551, 3149] (.B 765891263 .U (.W
    1231764991 [3, 11, 19, 37, 43, 113, 137, 3037, 51349] (.B 1231764991 .U (.W 1610416127 [5, 11]
    (.B 1610416127 (.W 2147483647 [3, 17, 31] (.B 2147483647 .U (.W 4085219953 [3, 113, 25217] (.B
    4085219953 .U (.W 6441664507 [3, 5, 19, 419] (.B 6441664507 .U (.W 12883329013 [3, 5, 7, 17, 43]
    (window129 (.B 19708239871 .U (.W 37491846943 [3, 5, 7, 31, 37, 33773] (.B 37491846943 .U (.W
    74983693885 [3, 5, 7, 821, 1201] (.W 137437872127 [3, 17, 79, 887] (.B 137437872127 .U (.W
    261455619871 [3, 5, 223, 88093] (.B 261455619871 .U (window131 (.B 261456134143 .U (.W
    522912268285 [3, 5, 13, 17093] (.W 1045824536569 [3, 7, 17, 19, 97, 107, 7207] (.W 2091649073137
    [3, 5, 11, 13, 101627] (.W 4183298146273 [3, 5, 7, 17, 379, 13367] (.W 8366596292545 [3, 5, 151,
    191, 23911] (.W 9597912817663 [3, 47, 431, 20333] (.B 9597912817663 (.W 19195825635325 [3] .L)
    (.W 16733159671807 [3, 5, 13, 29, 281] (.both 16733159671807 .L))))))))))))))))))))))))))) (.W
    1610600063 [] (.B 1610600063 (.W 2147483647 [3, 17, 14923] (.B 2147483647 .U (.W 4294967293 [3,
    5, 113, 25217, 33601] (.W 8589934585 [3, 5, 7, 19, 419] (.W 17179869169 [3, 5, 7, 17, 59] (.W
    19708239871 [3] (.B 19708239871 .U (.W 37491846943 [3, 5, 7, 31, 191, 33773] (.B 37491846943 .U
    (.W 39411668161 [] (.B 39411668161 .U (.W 78823336321 [3, 5, 11, 821, 1201] (.W 157646672641 [3,
    5, 17, 223, 887, 1531] (.W 261455619871 [3, 31, 9259, 88093] (.B 261455619871 .U (window131 (.B
    261456134143 .U (.W 522848436223 [3, 5, 7, 13, 23] (.B 522848436223 .U (.W 1045696872445 [3, 5,
    7, 11, 17, 19, 97] (.W 2091393744889 [3, 5, 7, 13, 83, 163, 7207, 101627] (.W 4182787489777 [3,
    5, 11, 17, 29, 1933, 13367] (.W 8365574979553 [3, 5, 19, 151, 379, 503, 23911] (.W 9597912817663
    [3, 47, 431, 13177] (.B 9597912817663 (.W 19195825635325 [3, 5, 43, 587] .L) (.W 16733159671807
    [3, 5, 29, 281] (.both 16733159671807 .L))))))))))))))))))))))))))) (.W 2147483647 [3, 5, 7, 17,
    31, 14923] (.B 2147483647 (.W 3221200127 [3, 5, 43, 113, 25217] (.B 3221200127 .U (.W 4085219953
    [3, 5, 7, 431] (.B 4085219953 .U (.W 7390589951 [3, 5, 19, 59, 79, 101, 127, 419, 9241, 27371,
    30431, 33601] (.B 7390589951 (.W 14781179901 [3, 5, 7, 17, 43] (.W 29562359801 [3, 5, 7, 59] (.W
    59124719601 [3, 5, 7, 31, 821, 33773, 269383] (.W 118249439201 [3, 5, 7, 11, 17, 887, 1201] (.W
    137437872127 [3, 5] (.B 137437872127 (.W 261455619871 [3, 5, 223, 9259, 88093] (.B 261455619871
    (.W 472997756863 [3, 5, 11, 23] (.B 472997756863 (.W 945995513725 [3, 5, 7, 11] (.W
    1891991027449 [3, 5, 7, 13] (.W 3783982054897 [3, 11, 1753, 13367] .L))) (.W 945995513725 [3, 5,
    7, 11] (.W 1891991027449 [3, 5, 7, 13] .L)))) (window131 (.B 261456134143 (.W 472997756863 [3,
    5, 11, 23] (.B 472997756863 (.W 945995513725 [3, 5, 7, 17] (.W 1891991027449 [3, 5, 7, 13, 163]
    (.W 3783982054897 [3, 5, 7, 11, 13367] .L))) (.W 945995513725 [3, 5, 7, 17] (.W 1891991027449
    [3, 5, 7, 13, 163] .L)))) (.W 472997756863 [3, 5, 11, 23] (.B 472997756863 (.W 522848436223 []
    (.B 522848436223 (.W 1045696872445 [3, 5, 7, 17] (.W 2091393744889 [3, 5, 7, 13] .L))
    certificate91)) (.W 522848436223 [] (.B 522848436223 (.W 1045696872445 [3, 7, 17] (.W
    2091393744889 [3, 5, 7, 13] .L)) certificate91)))))))) (.W 261455619871 [3, 5, 223, 9259, 88093]
    (.B 261455619871 (.W 472997756863 [3, 5, 23, 347] (.B 472997756863 (.W 945995513725 [3, 5, 7,
    11, 19] (.W 1891991027449 [3, 5, 7, 13, 43] .L)) (.W 945995513725 [3, 5, 7, 11, 19] .L)))
    (window131 (.B 261456134143 (.W 472997756863 [3, 5, 23, 347] (.B 472997756863 (.W 945995513725
    [3, 5, 7, 17, 19] (.W 1891991027449 [3, 5, 7, 13, 43, 163] .L)) (.W 945995513725 [3, 5, 7, 17,
    19] (.W 1891991027449 [3, 7, 13, 43, 163] .L)))) (.W 472997756863 [3, 5, 23, 347] (.B
    472997756863 (.W 522848436223 [] (.B 522848436223 (.W 1045696872445 [3, 5, 7, 17, 19] .L) (.W
    1045696872445 [3, 5, 7, 17, 19, 97] .L))) (.W 522848436223 [] (.B 522848436223 (.W 1045696872445
    [3, 7, 17, 19] .L) (.W 1045696872445 [3, 5, 7, 17, 19, 97] .L))))))))))))))) (.W 12254260223 [3,
    5, 7, 17, 43] (.B 12254260223 (.W 19708239871 [3, 5] (.B 19708239871 (window130 (.W 78832959481
    [3, 7, 17, 4937] (.W 137437872127 [3, 887] (.B 137437872127 (.W 274875744253 [3, 5, 59, 223,
    619] (.W 549751488505 [3, 5, 11] (.W 630663675871 [3, 7, 17] (.both 630663675871 (.W
    1261327351741 [3, 5, 7, 113] .L))))) (.W 274875744253 [3, 5, 59, 223, 619] (.W 549751488505 [3,
    5] (.W 630663675871 [3, 7, 17, 19] (.both 630663675871 (.W 1261327351741 [3, 7, 113] .L)))))))))
    (window130 (.W 78832959481 [3, 7, 17] (.W 137437872127 [3, 17, 887] (.both 137437872127 (.W
    274875744253 [3, 5, 59, 223] .L))))))) (.W 14977838891 [7, 11, 23, 109, 1187, 1237, 12893] (.B
    14977838891 (.W 19708239871 [3, 5, 7] (.B 19708239871 (.W 39416479741 [3, 7, 31, 33773] (.W
    78832959481 [3, 7, 11, 17, 31, 4937] (.W 137437872127 [3] (.B 137437872127 (.W 274875744253 [3,
    5, 23, 223, 619] (.W 549751488505 [3, 5, 11] .L)) (.W 274875744253 [3, 5, 23, 223, 347, 619] (.W
    549751488505 [3, 5] .L)))))) (.W 39411668161 [3, 7, 31, 33773] (.B 39411668161 (.W 78823336321
    [3, 17, 31] (.B 78823336321 (.W 137437872127 [3] (.B 137437872127 (.W 274875744253 [3, 5, 127,
    223] (.W 549751488505 [3, 5, 11] .L)) (.W 274875744253 [3, 5, 127, 223] .L))) (.W 137437872127
    [3] (.both 137437872127 (.W 274875744253 [3, 5, 223] .L))))) (.W 78823336321 [3, 7, 11, 17, 31]
    (.W 137437872127 [3, 17] (.B 137437872127 (.W 274875744253 [3, 5, 23, 31, 223] .L) (.W
    274875744253 [3, 5, 23, 31, 223, 347] .L)))))))) (.W 15746721791 [] (.B 15746721791 (window129
    (.B 19708239871 (.W 39416479741 [3, 7, 31, 33773] (.W 78832959481 [3, 5, 7, 11, 17, 167, 1201,
    4937] (.W 137437872127 [3, 5] (.B 137437872127 (.W 261455619871 [3, 5, 223, 619] (.B
    261455619871 (.W 522911239741 [3, 5, 11, 23] .L) (window131 (.B 261456134143 (.W 522912268285
    [3, 5, 11, 23] (.W 630663675871 [3, 5, 7, 17] (.both 630663675871 .L))) (.W 522848436223 [3, 5,
    11, 23] (.both 522848436223 .L)))))) (.W 261455619871 [3, 5, 223, 619] (.B 261455619871 (.W
    522911239741 [3, 5, 23, 347] .L) (window131 (.B 261456134143 (.W 522912268285 [3, 5, 23, 347]
    .L) (.W 522848436223 [3, 5, 23, 347] (.both 522848436223 .L)))))))))) (.W 37491846943 [3, 7, 31,
    33773] (.B 37491846943 (.W 74983693885 [3, 7, 11, 17, 167] (.W 137437872127 [3, 5] (.B
    137437872127 (.W 274875744253 [3, 5, 23, 223] .L) (.W 274875744253 [3, 5, 23, 223, 347] .L))))
    (.W 39411668161 [] (.B 39411668161 (.W 78823336321 [3, 5, 7, 17, 167, 1201] (.B 78823336321 (.W
    137437872127 [3] (.B 137437872127 (.W 261455619871 [3, 5, 127, 223] (.B 261455619871 (.W
    522911239741 [3, 5, 11] .L) (window131 (.both 261456134143 (.W 522912268285 [3, 5, 11] .L)))))
    (.W 261455619871 [3, 5, 127, 223] (.B 261455619871 (.W 522911239741 [3, 5] .L) (window131 (.both
    261456134143 (.W 522912268285 [3, 5] .L))))))) (.W 137437872127 [3] (.B 137437872127 (.W
    261455619871 [3, 5, 223] (.B 261455619871 .L (window131 (.both 261456134143 (.W 315293345287 [3,
    5, 11] (.both 315293345287 .L)))))) (.W 261455619871 [3, 5, 223] (.both 261455619871 .L))))))
    (.W 78823336321 [3, 5, 7, 11, 17, 167, 1201] (.W 137437872127 [3, 5, 17] (.both 137437872127 (.W
    261455619871 [3, 5, 31, 223] (.both 261455619871 .L))))))))))) (window129 (.B 19708239871 (.W
    29955677783 [3, 5, 11, 13, 4241, 17839] (.B 29955677783 (.W 59911355565 [3, 7, 31, 4937, 33773]
    (.W 119822711129 [3, 7, 11, 17] (.W 137437872127 [3, 59] (.B 137437872127 (.W 274875744253 [3,
    5, 23, 223, 619] .L) (.W 274875744253 [3, 5, 23, 223, 347, 619] .L))))) (.W 51539607551 [3, 5,
    7, 29, 31, 821, 1571, 2879, 4937, 33773, 73061] (.B 51539607551 (.W 103079215101 [3, 5, 7, 11,
    17, 887, 1201] (.W 137437872127 [3, 5] (.both 137437872127 certificate73))) (.W 103079215101 [3,
    5, 7, 11, 17, 19, 29, 569, 887, 1201, 11437] (.W 137437872127 [3, 5, 43, 167] (.B 137437872127
    (.W 206158430111 [3, 5, 7, 13, 53, 223, 619, 9259, 10529, 13103, 88093] (.both 206158430111 .L))
    (.W 206158430111 [3, 5, 7, 13, 53, 163, 223, 619, 1151, 9259, 10529, 13103, 88093] (.both
    206158430111 .L))))))))) (.W 29955677783 [3, 5, 7, 11, 13, 3083, 4241, 17839] (.B 29955677783
    (.W 39411668161 [3, 7, 31, 33773] (.B 39411668161 (.W 78823336321 [3, 17] (.B 78823336321 (.W
    137437872127 [59] (.both 137437872127 (.W 274875744253 [3, 5, 127, 223] .L))) (.W 137437872127
    [59] (.both 137437872127 (.W 274875744253 [3, 5, 223] .L))))) (.W 78823336321 [3, 7, 11, 17] (.W
    137437872127 [3, 17, 59] (.B 137437872127 (.W 274875744253 [3, 5, 23, 31, 223] .L) .L))))) (.W
    37491846943 [3, 7, 31, 33773] (.B 37491846943 (.W 51539607551 [3, 5, 2879, 73061] (.B
    51539607551 (.W 103079215101 [3, 5, 7, 11, 17, 887] (.W 137437872127 [3] (.B 137437872127 (.W
    274875744253 [3, 5, 11, 23, 223, 9259] .L) (.W 274875744253 [3, 5, 11, 23, 223, 347, 9259]
    .L)))) (.W 103079215101 [3, 5, 7, 11, 17, 19, 887, 11437] (.W 137437872127 [3, 5, 43, 167] (.B
    137437872127 (.W 206158430111 [3, 5, 53, 223, 9259, 13103] (.both 206158430111 .L)) (.W
    206158430111 [3, 5, 53, 223, 1151, 9259, 13103] (.both 206158430111 .L))))))) (.W 39411668161 []
    (.B 39411668161 (.W 51539607551 [3, 5, 29, 821, 1571, 2879, 73061] (.B 51539607551 (.W
    78823336321 [3, 5, 7, 17, 1201] (.B 78823336321 (.W 137437872127 [3, 887] (.both 137437872127
    (.W 261455619871 [3, 5, 11, 127, 223, 88093] (.both 261455619871 .L)))) (.W 137437872127 [3,
    887] (.both 137437872127 (.W 261455619871 [3, 5, 11, 223, 88093] (.both 261455619871 .L))))))
    (.W 78823336321 [3, 5, 7, 17, 1201, 11437] (.B 78823336321 (.W 137437872127 [3, 5, 7, 19, 167,
    569, 887] (.B 137437872127 (.W 206158430111 [3, 5, 7, 13, 53, 127, 223, 88093] (.both
    206158430111 .L)) (.W 206158430111 [3, 5, 7, 13, 53, 127, 163, 223, 1151, 88093] (.both
    206158430111 .L)))) (.W 137437872127 [3, 5, 7, 19, 167, 569, 887] (.B 137437872127 (.W
    206158430111 [3, 5, 7, 13, 53, 223, 88093] (.both 206158430111 .L)) .L)))))) (.W 51539607551 [3,
    5, 29, 821, 1571, 2879, 73061] (.B 51539607551 (.W 103079215101 [3, 5, 7, 11, 17, 887, 1201] (.W
    137437872127 [3, 5] (.both 137437872127 certificate74))) (.W 103079215101 [3, 5, 7, 11, 17, 19,
    29, 569, 887, 1201, 11437] (.W 112475540831 [167] (.B 112475540831 .L (.W 137437872127 [3, 5, 7,
    43] (.both 137437872127 .L))))))))))))))))))))))))))) (.W 3221200127 [3, 5, 43, 113, 25217] (.B
    3221200127 (.W 6442400253 [3, 5, 19, 419, 33601] (.W 12884800505 [3, 5, 7, 17] (.W 19708239871
    [3, 7, 41, 59] (.B 19708239871 (window130 (.W 78832959481 [3, 5, 11, 211, 821, 1201, 4937] .L))
    (.W 37491846943 [3, 5, 7, 31, 33773] (.B 37491846943 (.W 74983693885 [3, 5, 11, 211] .L) (.W
    39411668161 [] (.B 39411668161 (.W 78823336321 [3, 5, 211, 821, 1201] .L) (.W 78823336321 [3, 5,
    11, 211, 821, 1201] .L))))))))) (.W 4085219953 [3, 5, 7, 431] (.B 4085219953 (.W 7390589951 [3,
    19, 59, 101, 419, 30431, 33601] (.B 7390589951 (.W 14781179901 [3, 5, 7] (.W 29562359801 [3, 5,
    7] (.W 32681759623 [269383] (.B 32681759623 (.W 65363519245 [3, 5, 31, 33773] (.W 130727038489
    [3, 5, 11, 887] .L)) (.W 65363519245 [3, 5, 31, 33773] .L))))) (.W 14781179901 [3, 5, 7, 11,
    1237] (.W 15746721791 [7] (.B 15746721791 (.W 19708239871 [3, 7] (.B 19708239871 (.W 32681759623
    [3] (.both 32681759623 (.W 65363519245 [3, 31, 167, 4937, 33773] .L))) (.W 32681759623 [3] (.B
    32681759623 (.W 39411668161 [3, 31, 33773] (.B 39411668161 (.W 78823336321 [3, 5, 167] .L) (.W
    78823336321 [3, 5, 11, 167] .L))) (.W 39411668161 [3, 31, 33773] (.B 39411668161 (.W 78823336321
    [3, 167] .L) (.W 78823336321 [3, 11, 167] .L))))))) (.W 19708239871 [3, 7] (.B 19708239871 (.W
    32681759623 [5, 7, 13, 173] (.B 32681759623 (.W 51539607551 [3, 5, 31, 4937, 33773] (.B
    51539607551 (.W 103079215101 [3, 5, 11, 887] .L) (.W 103079215101 [3, 5, 7, 11, 19, 887, 11437]
    .L))) (.W 51539607551 [3, 5, 31, 4937, 33773] (.B 51539607551 (.W 103079215101 [3, 11, 887] .L)
    .L)))) (.W 32681759623 [5, 7, 13, 173, 3083] (.both 32681759623 certificate14))))))))) (.W
    7390589951 [3, 5, 19, 59, 79, 101, 127, 419, 27371, 30431, 33601] (.B 7390589951 (.W 14781179901
    [3, 5, 7, 17, 43] (.W 29562359801 [3, 5, 7, 59] (.W 59124719601 [3, 5, 7, 31, 821, 33773,
    269383] .L))) (.W 12254260223 [3, 5, 7, 17, 43] (.B 12254260223 (.W 19708239871 [3] (.both
    19708239871 (window130 .L))) (.W 14977838891 [7, 11, 23, 1187, 1237, 12893] (.B 14977838891 (.W
    19708239871 [3, 7] (.B 19708239871 (.W 39416479741 [3, 7, 31, 33773] .L) (.W 39411668161 [3, 7,
    31, 33773] (.both 39411668161 .L)))) (.W 15746721791 [] (.B 15746721791 (window129 (.B
    19708239871 (.W 39416479741 [3, 7, 31, 33773] .L) (.W 37491846943 [3, 7, 31, 33773] (.both
    37491846943 .L)))) (window129 (.B 19708239871 (.W 29955677783 [3, 5, 11, 13, 4241, 17839] (.B
    29955677783 .L (.W 51539607551 [3, 5, 7, 29, 31, 821, 1571, 4937, 33773, 73061] (.both
    51539607551 .L)))) (.W 29955677783 [3, 5, 7, 11, 13, 3083, 4241, 17839] (.both 29955677783
    .L))))))))))))))))))))))))))))))))))) (.W 33554167 [3, 5, 7, 11, 19, 37, 43, 787, 2357] (.B
    33554167 (.W 47868203 [3, 31] (.B 47868203 (.W 95736405 [3, 5, 13, 17] (.W 191472809 [3, 7] (.W
    191472811 [] (.B 191472811 (.W 382945621 [3, 5, 7, 13, 17] (.W 765891241 [3, 17, 233] (.W
    1073733343 [3] (.B 1073733343 (.W 1231764991 [3, 5] (.B 1231764991 (.W 1531782487 [5] (.B
    1531782487 (window104 (.B 2147483647 (.W 4294967293 [3, 7, 11, 59] (.W 8589934585 [3, 17, 19,
    9241] (.W 17179869169 [3, 5, 7, 83857] .L))) (.W 4294967293 [3, 7, 11, 59] (.W 8589934585 [3,
    17, 19] .L)))) (window104 (.B 2147483647 (.W 4294967293 [3, 11, 59] (.W 8589934585 [3, 17, 19,
    73, 9241] .L)) (.W 4294967293 [3, 11, 59] (.W 8589934585 [3, 17, 19, 73] .L)))))) (.W 1531782487
    [5] (.B 1531782487 (window104 (.B 2147483647 (.W 4294967293 [3, 7, 59] (.W 8589934585 [3, 17,
    19, 419, 9241] .L)) (.W 4294967293 [3, 7, 59] (.W 8589934585 [3, 17, 19, 419] .L)))) (window104
    (.B 2147483647 (.W 4294967293 [3, 59] (.W 8589934585 [3, 17, 19, 73, 419, 9241] .L)) (.W
    4294967293 [3, 59] .L))))))) (.W 1231764991 [3, 5] (.B 1231764991 (.W 1531782487 [5] (.B
    1531782487 (window103 (.B 2147483647 (.W 4294967293 [3, 5, 7, 11, 59] (.W 8589934585 [3, 19,
    9241] .L)) (.W 4294967293 [3, 5, 7, 11, 59] (.W 8589934585 [3, 19] .L)))) (window103 (.B
    2147483647 (.W 4294967293 [3, 5, 11, 59] (.W 8589934585 [3, 19, 73, 9241] .L)) (.W 4294967293
    [3, 5, 11, 59] .L))))) (.W 1531782487 [5] (.B 1531782487 (window103 (.B 2147483647 (.W
    4294967293 [3, 5, 7, 59] (.W 8589934585 [3, 19, 419, 9241] .L)) (.W 4294967293 [3, 5, 7, 59]
    .L))) (window103 (.both 2147483647 (.W 4294967293 [3, 5, 59] .L))))))))))) (.W 382945621 [3, 5,
    7, 13, 17] (.W 765891241 [3, 233] (.W 1073733343 [11] (.B 1073733343 (.W 1231764991 [3, 5] (.B
    1231764991 (window104 (.B 2147483647 (.W 4294967293 [3, 11, 59, 4549] .L) .L)) certificate66))
    (.W 1231764991 [3, 5] (.both 1231764991 certificate66)))))))))) (.W 95736405 [3, 5, 7, 11, 13,
    17, 19, 47, 83, 1201, 7669] (.W 191472809 [3, 5, 7, 11, 13, 17, 37, 6761] (.W 201325001 [5,
    4219] (.B 201325001 (.W 402650001 [3, 5, 7, 13, 17] (.W 805300001 [3, 5, 7, 233] .L)) (.W
    402650001 [3, 5, 7, 13, 17, 29, 31, 103, 1223, 3221, 5011] (.W 765891263 [3, 5, 7, 71, 233,
    3149] (.both 765891263 .L))))))))) (.W 47868203 [3, 31] (.B 47868203 (.W 95736405 [3, 5, 13] (.W
    191472809 [3, 7, 367] (.W 191472811 [] (.B 191472811 (.W 382945621 [3, 7, 13, 17] (.W 765891241
    [3, 7, 17, 233] .L)) (.W 382945621 [3, 7, 13, 17] .L))))) (.W 95736405 [3, 5, 7, 11, 13, 19, 47,
    83, 1201, 2707, 7669] (.W 191472809 [3, 5, 7, 11, 13, 17, 37, 41, 367, 6761] (.W 382945617 [3,
    5, 7, 13, 17, 29, 1223, 3221, 4219] .L)))))))))))))) (.W 4811581 [3, 5] (.B 4811581 (window42
    (.B 9623161 .U (window51 (.B 15377657 (window55 (.B 16777183 .U (.W 33554365 [3, 5] (.W 67108351
    [3, 11, 31, 59, 83, 131] (.B 67108351 (.W 134216701 [3, 5, 11] (.W 153970591 [3, 7, 31] (.B
    153970591 (window92 (.W 536866807 [3, 5, 7, 23] (.B 536866807 (window100 (.W 1231764727 [3, 5,
    29] (.B 1231764727 (.W 2147483647 [3, 19, 14923] (.B 2147483647 (window111 (.W 8170488607 [3, 5,
    9241] certificate48)) (window111 (.W 8170488607 [3, 5] certificate48)))) (.W 2147483647 [3, 19,
    14923] (.B 2147483647 (window116 (.W 8170488607 [3, 5, 9241, 18517] (.B 8170488607 (.W
    16340977213 [3, 7, 53] .L) (.W 16340977213 [3, 7, 53, 1447] .L)))) (window116 (.W 8170488607 [3,
    5, 18517] certificate90))))))) (window100 (.W 1231764727 [3, 5] (.B 1231764727 (.W 2147483647
    [3, 7, 19, 14923] (.B 2147483647 (window111 (.W 8170488607 [3, 5, 9241] certificate90))
    (window111 (.W 8170488607 [3, 5] certificate90)))) (.W 2147483647 [3, 7, 19, 14923] (.B
    2147483647 (window116 (.W 8170488607 [3, 5, 9241, 18517] certificate90)) (window116 .L)))))))))
    (window92 (.W 536866807 [3, 5, 7] (.B 536866807 (.W 1073733613 [3, 7, 19, 29, 233] (.W
    2147467225 [3, 5, 19, 29, 14923] .L)) (.W 1073733613 [3, 7, 19, 29, 233] (.W 2147467225 [3, 5,
    19, 14923] .L)))))))) (.W 134216701 [3, 5, 11, 349] (.W 153970591 [3, 7] (.B 153970591 (window92
    (.W 615882361 [3, 5, 7, 23, 233] (.W 1231764721 [3, 5, 7, 19, 8941] .L))) (window92 (.W
    615882361 [3, 5, 7, 233] (.W 1231764721 [3, 5, 7, 19, 29, 8941] .L))))))))))) (window55 (.B
    16777183 (.W 33554365 [3, 5, 11, 19, 43, 233, 787, 2357] (.W 47868203 [3, 5, 31, 131] (.B
    47868203 (.W 67108351 [] (.B 67108351 .U (window85 (.W 153970591 [3, 7, 19] (.B 153970591 (.W
    191472811 [3] (.B 191472811 .U (.W 382945621 [3, 11, 13, 23] (.W 765891241 [3, 5, 233] (.W
    1231764727 [3, 11, 8941] (.B 1231764727 (window105 (.B 2147483647 (.W 4294967293 [3, 7, 13,
    4549] (.W 8589934585 [3, 5, 19, 9241] .L)) (.W 4294967293 [3, 7, 13, 4549] (.W 8589934585 [3, 5,
    19] .L)))) (window105 (.B 2147483647 (.W 4294967293 [3, 13, 4549] (.W 8589934585 [3, 5, 19,
    9241, 18517] .L)) (.W 4294967293 [3, 13, 4549] .L))))))))) (.W 191472811 [3] (.B 191472811 (.W
    382945621 [3, 11, 13] (.W 765891241 [3, 5, 17, 29, 233] (.W 1531782481 [3, 5, 8941] (.W
    1531782487 [] (.B 1531782487 (window107 (.both 2147483647 (.W 4294967293 [3, 7, 13] .L)))
    (window107 (.both 2147483647 (.W 4294967293 [3, 13] .L)))))))) (.W 382945621 [3, 11, 13] (.W
    765891241 [3, 5, 29, 233] (.W 1531782481 [3, 5, 11, 8941] .L)))))))))) (.W 67108351 [3, 7, 11,
    13, 29, 83, 97, 1201, 7669] (.B 67108351 (.W 100663097 [3, 5, 13, 6761] (.B 100663097 (.W
    153970591 [3, 7, 11, 31] (.B 153970591 .U (.W 307941181 [3, 5, 7] (.W 536866807 [3, 5, 13, 43]
    (.B 536866807 (.W 1073733613 [3, 19, 29, 233] (.W 2147467225 [3, 5, 29, 197, 14923] (window103
    (.B 2147483647 (.W 4294967293 [3, 5, 13, 25217, 33601] (.W 8589934585 [3, 5, 19, 23, 9241,
    28817] .L)) (.W 4294967293 [3, 5, 13, 25217, 33601] .L))))) (.W 1073733613 [3, 19, 29, 233] (.W
    2147467225 [3, 5, 197, 14923] (.W 2147483647 [7] (.both 2147483647 (.W 4294967293 [3, 5, 13,
    25217, 33601] .L)))))))))) (.W 153970591 [3, 5, 7, 11, 19, 31, 37] (.B 153970591 (.W 307941181
    [3, 5, 7, 1223, 3221, 4219] (.W 536866807 [3, 5, 13, 23, 31, 103, 2551, 3149, 5011] (.B
    536866807 (window96 (.B 765891263 (.W 1231764727 [3, 29] (.B 1231764727 (window105 (.B
    2147483647 (.W 3063565051 [3, 7] (.B 3063565051 (.W 6127130101 [3, 5, 19, 9241] .L) .L)) (.W
    3063565051 [3, 7] (.both 3063565051 .L)))) (window105 (.B 2147483647 certificate72 .L)))) (.W
    1231764727 [3, 5, 11, 19, 29, 37, 43, 113, 51349] (.B 1231764727 (.W 1610416127 [5, 11] (.B
    1610416127 (window107 (.both 2147483647 (.W 4294967293 [3, 5, 7, 25217] .L))) certificate35))
    (.W 1610416127 [5, 11] (.B 1610416127 (window107 (.both 2147483647 (.W 4294967293 [3, 5, 25217]
    .L))) certificate35)))))) (window96 (.B 765891263 (.W 1231764727 [3] (.B 1231764727 (.W
    2147483647 [3, 5, 7, 17] (.B 2147483647 (.W 3063565051 [3, 7] (.both 3063565051 .L)) .L)) (.W
    2147483647 [3, 5, 7, 17] certificate86))) (.W 805300211 [11, 37] (.B 805300211 (.W 1231764727
    [3, 19] (.both 1231764727 certificate49)) (.W 1231764727 [3, 5, 19, 43, 113, 51349] (.B
    1231764727 (.W 1610416127 [5, 11] (.B 1610416127 (window106 (.B 2147483647 (.W 4294967293 [3, 5,
    7, 25217] .L) .L)) (.W 2147483647 [3, 5, 7, 17, 71, 14923] (.B 2147483647 (.W 4294967293 [3, 5,
    7, 43, 73, 431, 25217, 33601] .L) .L)))) (.W 1610416127 [5, 11] (.B 1610416127 certificate58 (.W
    2147483647 [3, 5, 7, 17, 71, 14923] certificate86)))))))))))) (.W 307941181 [3, 5, 7, 19, 1223,
    3221, 4219] (.W 536866807 [3, 5, 13, 31, 103, 2551, 3149, 5011] (.B 536866807 (.W 765891263 [3,
    5, 29, 233] (.B 765891263 (.W 1531782525 [3, 5, 29] .L) (.W 1531782525 [3, 5, 7, 11, 19, 29, 37,
    43, 113, 51349] .L))) (.W 765891263 [3, 5, 29, 233] (.B 765891263 (.W 1531782525 [3, 5] .L) (.W
    805300211 [11, 37] (.B 805300211 (.W 1610600421 [3, 5, 19] .L) (.W 1610416127 [3, 5, 7, 11, 19,
    43, 113, 51349] (.both 1610416127 .L))))))))))))) (.W 100663097 [3, 5, 7, 13, 6761] (.B
    100663097 (.W 153970591 [3, 7, 11, 349] (.B 153970591 (window92 (.W 615882361 [3, 5, 13, 23, 43,
    233] (.W 1231764721 [3, 19, 8941] .L))) (window92 (.W 615882361 [3, 5, 13, 43, 233] (.W
    1231764721 [3, 19, 29, 8941] .L))))) (.W 153970591 [3, 5, 7, 11, 19, 37, 349] (.B 153970591 (.W
    307941181 [3, 5, 7, 11, 1223, 3221, 4219] (.W 402650111 [13, 23, 31, 103, 5011, 14821] (.B
    402650111 (.W 805300221 [3, 5, 233] .L) (.W 765891263 [3, 5, 233, 2551, 3149] (.both 765891263
    .L))))) (.W 307941181 [3, 5, 7, 11, 19, 1223, 3221, 4219] (.W 402650111 [3, 13, 31, 103, 5011,
    14821] (.B 402650111 (.W 805300221 [3, 5, 29, 233] .L) (.W 765891263 [3, 5, 29, 233, 2551, 3149]
    (.both 765891263 .L)))))))))))))) (.W 33554365 [3, 5, 11, 19, 43, 233, 787, 2357] (.W 47868203
    [3, 31, 131] (.B 47868203 (.W 67108351 [] (.B 67108351 (window85 (.W 153970591 [3, 7, 31] (.B
    153970591 (.W 191472811 [3] (.both 191472811 (.W 382945621 [3, 7, 13, 23] .L))) (.W 191472811
    [3] (.both 191472811 (.W 382945621 [3, 7, 13] .L)))))) (window85 (.W 153970591 [3, 7] (.B
    153970591 (.W 191472811 [3] (.both 191472811 (.W 382945621 [3, 7, 11, 13, 23] .L))) (.W
    191472811 [3] (.both 191472811 (.W 382945621 [3, 7, 11, 13] .L)))))))) (.W 67108351 [3, 7, 11,
    13, 19, 29, 83, 97, 1201, 7669] (.B 67108351 (.W 134216701 [3, 5, 7, 11, 13, 17, 37, 6761] (.W
    153970591 [3, 7, 31] (.B 153970591 (.W 307941181 [3, 5, 7, 29, 1223, 3221, 4219] .L) (.W
    307941181 [3, 5, 7, 19, 29, 1223, 3221, 4219] .L)))) (.W 134216701 [3, 5, 7, 11, 13, 17, 37,
    349, 6761] (.W 153970591 [3, 7] (.B 153970591 (.W 307941181 [3, 5, 7, 11, 29, 1223, 3221, 4219]
    .L) (.W 307941181 [3, 5, 7, 11, 19, 29, 1223, 3221, 4219] .L))))))))))))))) (window42 (window51
    (.B 15377657 (window55 (.B 16777183 (.W 33554365 [3, 5, 37] (.W 67108351 [3, 5, 11, 31, 59, 83]
    certificate50)) (.W 33554365 [3, 5, 37] (.W 67108351 [3, 11, 31, 59, 83] (.B 67108351 (.W
    134216701 [3, 5, 11, 13] .L) (.W 134216701 [3, 5, 11, 13, 349] .L)))))) (window55 (.B 16777183
    (.W 33554365 [3, 5, 7, 11, 19, 37, 43, 233, 787, 2357] (.W 47868203 [3, 5, 31] (.B 47868203 (.W
    67108351 [] (.B 67108351 (.W 134216701 [3, 5, 13] .L) .L)) (.W 67108351 [3, 7, 11, 13, 47, 83,
    97, 1201, 7669] (.B 67108351 (.W 100663097 [3, 5, 13, 6761] (.both 100663097 .L)) (.W 100663097
    [3, 5, 7, 13, 6761] (.both 100663097 .L))))))) (.W 33554365 [3, 5, 7, 11, 19, 37, 43, 233, 787,
    2357] (.W 47868203 [3, 31] (.B 47868203 (.W 67108351 [] certificate87) (.W 67108351 [3, 7, 11,
    13, 19, 47, 83, 97, 1201, 7669] certificate87)))))))))))))))
    [2562943, 2405791, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2562943 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk14 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [2405791, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [2562943, 1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2562943) : False := by
  exact sound C
    (.W 3145721 [11, 61, 113] (.B 3145721 (.W 4194271 [7] (.B 4194271 (.W 4811581 [3] (.B 4811581 .U
    (window44 (.W 19246321 [3, 5, 19, 1531] (.W 19502401 [37] (.B 19502401 (window63 (.B 33554167
    (.W 67108333 [3, 5, 11, 31] (.W 134216665 [3, 13, 17] (.W 156019207 [3, 7] (.B 156019207 (.W
    201326143 [] (.both 201326143 (.W 402652285 [3, 5, 7, 17, 41] .L))) (.W 201326143 [] (.both
    201326143 (.W 402652285 [3, 5, 7, 17] .L))))))) (.W 67108333 [3, 5, 11, 31] (.W 134216665 [3,
    13] (.W 156019207 [3, 7, 367] (.both 156019207 (.W 201326143 [] (.both 201326143 .L))))))))
    (window64 (.B 33554167 (window68 (.B 41007103 (.W 82014205 [3, 5, 11, 13, 17, 83] (.W 164028409
    [3, 5, 7, 11] (.W 201326143 [3] (.both 201326143 (.W 402652285 [3, 5, 7, 17, 307] .L))))) (.W
    82014205 [3, 5, 11, 13, 17, 83] (.W 164028409 [3, 7, 11] .L)))) (window68 (.B 41007103 (.W
    82014205 [3, 5, 11, 13, 83] (.W 164028409 [3, 5, 7, 11, 367] .L)) (.W 82014205 [3, 5, 11, 13,
    83] (.W 164028409 [3, 7, 11, 367] .L)))))))))))) (.W 4811581 [3] (.B 4811581 (window44 (.B
    9623161 (.W 19246321 [3, 5, 19, 71, 1531] (.W 19502401 [1571] (.B 19502401 (.W 39004801 [3, 31]
    (.W 67108351 [5, 11] (.B 67108351 .U (window81 (.B 76985287 .U (.W 153970573 [3, 7] (.W
    156019207 [3] (.B 156019207 (.W 201326143 [] (.B 201326143 .U (.W 402652285 [3, 7, 11, 41] (.W
    805304569 [3, 233] (.W 1231764607 [3, 5, 19, 8941] (.B 1231764607 (.W 2147205121 [3, 5] (.B
    2147205121 (window102 (.B 2147483647 .U (.W 4294967293 [3, 11, 151, 227] (.W 8589934585 [3, 23]
    (.W 17179869169 [3, 5, 7, 821] (.W 34359738337 [3, 5] (.W 68719476673 [3, 19, 31, 373, 1487]
    .L))))))) (window103 (.B 2147483647 (.W 4294967293 [3, 13, 151, 227, 33601] (.W 8589934585 [3,
    13, 23, 9241] (.W 17179869169 [3, 5, 7, 61] (.W 34359738337 [3, 5, 53] (.W 68718952447 [3, 11,
    19, 31, 1487] (.B 68718952447 (.W 137437904893 [3, 7, 17] .L) (.W 137437904893 [3, 7, 17, 619]
    .L))))))) (.W 4294967293 [3, 13, 151, 227, 33601] (.W 8589934585 [3, 13, 23] (.W 17179869169 [3,
    5, 7, 61] (.W 34359738337 [3, 5, 53] .L)))))))) (.W 2147205121 [3, 5] (.B 2147205121 (window102
    (.B 2147483647 (.W 4294967293 [3, 11, 227] (.W 8589934585 [3, 23, 113, 9241] (.W 17179869169 [3,
    5, 7, 821] (.W 34359738337 [3, 5, 7] .L)))) (.W 4294967293 [3, 11, 227] (.W 8589934585 [3, 23,
    113] (.W 17179869169 [3, 5, 7, 821] .L))))) (window103 (.B 2147483647 (.W 4294967293 [3, 13,
    227, 33601] (.W 8589934585 [3, 13, 23, 113, 9241] (.W 17179869169 [3, 5, 7, 61] .L))) (.W
    4294967293 [3, 13, 227, 33601] (.W 8589934585 [3, 13, 23, 113] (.W 17179869169 [3, 5, 7, 61]
    .L))))))))))))) (.W 201326143 [] (.B 201326143 (.W 402652285 [3, 7, 11] (window97 (.W 1231764607
    [3, 19, 8941] (.B 1231764607 (.W 2147205121 [3, 11] (.B 2147205121 (window102 (.B 2147483647 (.W
    4294967293 [3, 11, 29, 151] (window125 (.W 9985229311 [3, 5, 7] (.both 9985229311 (.W
    19970458621 [3, 5, 821] .L))))) (.W 4294967293 [3, 11, 29, 151] (.W 8589934585 [3, 5] .L))))
    (window103 (.B 2147483647 (.W 4294967293 [3, 13, 29, 151, 33601] (.W 8589934585 [3, 5, 13, 9241]
    (.W 9985229311 [3, 5, 7] (.B 9985229311 (.W 19970458621 [3, 5, 7, 61] .L) .L)))) (.W 4294967293
    [3, 13, 29, 151, 33601] (.W 8589934585 [3, 5, 13] .L)))))) (.W 2147205121 [3, 11] (.B 2147205121
    (window102 (.B 2147483647 (.W 4294967293 [3, 11, 29] (.W 8589934585 [3, 5, 113, 9241] .L)) (.W
    4294967293 [3, 11, 29] (.W 8589934585 [3, 5, 113] .L)))) (window103 (.B 2147483647 (.W
    4294967293 [3, 13, 29, 33601] (.W 8589934585 [3, 5, 13, 113, 9241] .L)) (.W 4294967293 [3, 13,
    29, 33601] (.W 8589934585 [3, 5, 13, 113] .L)))))))))) (.W 402652285 [3, 7, 11] (.W 805304569
    [3, 7, 233] (.W 1231764607 [3, 5, 19, 8941] (.both 1231764607 (.W 2147205121 [3] (.both
    2147205121 .L)))))))))))))))) (.W 39004801 [3, 5, 31] (.W 41007103 [3] (.B 41007103 (.W 67108351
    [3, 5, 11, 83] (.B 67108351 (window81 (.B 76985287 (.W 153970573 [3, 5, 7, 11, 31] (.W 201326143
    [3, 43] (.B 201326143 (.W 402652285 [3, 5, 7, 307] (window93 (.B 536866807 (window99 (.W
    2147467225 [3, 5, 11, 29, 14923] (window103 (.B 2147483647 .U (window120 (window121 (.W
    17179869169 [3, 5, 7, 59] (.W 34359738337 [3, 5, 7] (.W 68719476673 [3, 5, 7, 11, 31, 283] (.W
    137438953345 [3, 5, 7, 118691] (.W 159763673287 [3, 5, 223] (.B 159763673287 (.W 319527346573
    [3, 7, 23] .L) (.W 261456134143 [3, 313] (.both 261456134143 .L)))))))))))))) (window99 (.W
    2147467225 [3, 5, 11, 14923] (.W 2147483647 [7] (.B 2147483647 (window120 (window123 (.W
    17179869169 [3, 5, 7] .L))) (window120 (window122 .L))))))))) (.W 402652285 [3, 5, 7, 307]
    (window93 (.B 536866807 (window99 (.W 2147467225 [3, 5, 29, 14923] (window103 (.both 2147483647
    (.W 4294967293 [3, 5, 227, 379, 33601] .L))))) (window99 (.W 2147467225 [3, 5, 14923] (.W
    2147483647 [7] (.both 2147483647 (.W 4294967293 [3, 5, 227, 379, 33601] .L))))))))))) (.W
    153970573 [3, 5, 7, 11, 31] (.W 201326143 [3] (.B 201326143 (.W 402652285 [3, 5, 7, 307]
    (window93 (.B 536866807 (.W 1073733613 [3, 19, 233] (.W 1231764607 [3, 29] (.B 1231764607 (.W
    2147483647 [3, 5, 11, 14923] certificate86) .L))) (.W 1073733613 [3, 19, 233] .L)))) (.W
    402652285 [3, 5, 7, 307] (window93 certificate47))))))) (window81 (.B 76985287 (.W 153970573 [3,
    5, 7, 11, 349] (.W 201326143 [3, 43] (.B 201326143 (.W 402652285 [3, 5, 7, 11, 307] (.W
    805304569 [3, 5, 233] (.W 1610609137 [3, 5, 19, 8941] .L))) certificate92))) (.W 153970573 [3,
    5, 7, 11, 349] (.W 201326143 [3] (.both 201326143 certificate92))))))) (.W 67108351 [3, 5, 11,
    83] (.B 67108351 (window81 (.B 76985287 (.W 153970573 [3, 7, 11, 13, 31] (.W 201326143 [3, 5,
    43] (.B 201326143 (.W 402652285 [3, 5, 7, 251] (window93 (.both 536866807 (.W 1073733613 [3, 5,
    19, 23, 233] .L)))) (.W 402652285 [3, 5, 7, 251] (window93 (.B 536866807 (.W 1073733613 [3, 5,
    19, 23, 233] .L) .L)))))) (.W 153970573 [3, 7, 11, 13, 31] (.W 201326143 [3, 5] (.B 201326143
    (.W 402652285 [3, 5, 7, 251] (window93 (.both 536866807 .L))) (.W 402652285 [3, 5, 7, 251]
    .L)))))) (window81 (.B 76985287 (.W 153970573 [3, 7, 11, 13, 349] (.W 201326143 [3, 5, 43]
    (.both 201326143 (.W 402652285 [3, 5, 7, 11, 251] .L)))) (.W 153970573 [3, 7, 11, 13, 349] (.W
    201326143 [3, 5] (.both 201326143 (.W 402652285 [3, 5, 7, 11, 251] .L)))))))))))))) (.W 19246321
    [3, 5, 19, 71, 1531] (window61 (.B 19502401 (.W 39004801 [3, 31, 131] (.W 67108351 [5, 11] (.B
    67108351 (.W 134216701 [3] (.W 153970591 [7, 31] (.B 153970591 (.W 156019207 [] (.B 156019207
    (.W 201326143 [] (.both 201326143 .L)) .L)) .L))) (.W 134216701 [3] .L)))) (.W 39004801 [3, 5,
    31, 131] (.W 41007103 [3] (.B 41007103 (.W 67108351 [3, 5, 11, 83] (.B 67108351 (.W 134216701
    [3, 5, 11] .L) (.W 134216701 [3, 5, 11, 349] .L))) (.W 67108351 [3, 5, 11, 83]
    certificate50))))))))) (window44 (.W 19246321 [3, 5, 19, 71, 1531] (.W 19502401 [37] (.B
    19502401 (.W 39004801 [3, 31] (.W 67108351 [5, 11] certificate87)) (.W 39004801 [3, 5, 31] (.W
    41007103 [3] (.both 41007103 certificate75))))))))))) (.W 4194271 [5, 7, 13] (.B 4194271 (.W
    4811581 [3, 5] (.B 4811581 (.W 9623161 [3, 5, 7, 13, 23, 47] (.B 9623161 (window54 (.B 16777183
    (.W 19502401 [3, 1571] (.B 19502401 (window65 (.B 33554167 .U (.W 67108333 [3, 5, 11, 31, 1201,
    2707, 7669] (window81 (.B 76985287 (.W 100663097 [3, 41, 6761] (.B 100663097 (.W 156019207 [3,
    7, 43, 367] (.B 156019207 .U (.W 312038413 [3, 7] (.W 624076825 [3, 5, 7, 43, 233] (.W
    1248153649 [3, 7, 19] (.W 2147483647 [3, 31, 197] (.both 2147483647 (.W 4294967293 [3, 29, 379,
    33601] .L)))))))) (.W 156019207 [3, 5, 7, 19, 43, 367] (.B 156019207 (.W 312038413 [3, 5, 7, 13,
    1223] (.W 624076825 [3, 5, 7, 41, 103, 233, 2551, 2749, 3149] (.W 936115241 [3, 11, 53, 113,
    3037, 51349] (.B 936115241 (.W 1872230481 [3, 19] (.W 2147483647 [3, 17, 31] (.B 2147483647 (.W
    3744460963 [379] (.both 3744460963 .L)) .L))) (.W 1610416127 [3, 5, 19] (.B 1610416127 (.W
    2147483647 [17, 31] (.B 2147483647 (.W 4294967293 [3, 379] .L) .L)) (.W 1610600063 [] (.B
    1610600063 (window107 (.B 2147483647 (.W 4294967293 [3, 379, 33601] .L) .L)) (.W 2147483647 [3,
    5, 7, 17, 31, 61] (.B 2147483647 (.W 3221200127 [3, 5, 379] (.both 3221200127 .L)) .L))))))))))
    (.W 312038413 [3, 5, 7, 13, 29, 1223] (.W 624076825 [3, 5, 7, 11, 103, 233, 2551, 2749, 3149]
    (.W 936115247 [7, 11, 53, 113, 3037, 51349] (.B 936115247 (.W 1872230493 [3, 19] .L) (.W
    1610416127 [3, 19] (.both 1610416127 .L)))))))))) (.W 100663097 [3, 41, 6761] (.B 100663097 (.W
    156019207 [3, 7, 367] (.B 156019207 (.W 312038413 [3, 7] (.W 624076825 [3, 7, 41, 43, 233] (.W
    1231764607 [3, 19] (.B 1231764607 (.W 2147483647 [3, 5, 31, 197] certificate86) .L)))) (.W
    312038413 [3, 7] (.W 624076825 [3, 7, 43, 233] (.W 1231764607 [3, 7, 19] (.both 1231764607
    .L)))))) (.W 156019207 [3, 5, 7, 19, 107, 367] (.B 156019207 (.W 312038413 [3, 5, 7, 13, 17,
    1223] (.W 461911727 [5, 41, 103, 2551, 3149] certificate51)) (.W 312038413 [3, 5, 7, 13, 17, 29,
    1223] (.W 461911727 [3, 5, 103, 2551, 3149] certificate51))))))))))) (window62 (.B 30755327
    (window64 (.B 33554167 (window75 (.W 76985287 [3, 17] (.B 76985287 (.W 123021307 [] (.B
    123021307 .U (.W 246042613 [3, 7, 11, 19, 43] (.W 492085225 [3, 5, 7] (.W 984170449 [3, 5, 11,
    233] (.W 1073733343 [3, 19] (.B 1073733343 (.W 2147466685 [3, 7, 14923] (.W 2147483647 [5, 17]
    (.B 2147483647 (window120 (.W 8589934585 [3, 5, 17, 9241, 40697] .L)) (window120 (.W 8589934585
    [3, 5, 17, 40697] .L))))) (.W 2147466685 [3, 7, 14923] (window107 (.B 2147483647 (window120 (.W
    8589934585 [3, 5, 9241, 40697] .L)) (window120 .L))))))))))) (.W 123021307 [] (.B 123021307 (.W
    246042613 [3, 7, 11, 19] (.W 492085225 [3, 5, 7, 239] (.W 984170449 [3, 5, 233] (.W 1073733343
    [3, 5, 19] (.B 1073733343 (.W 1231764607 [3] (.B 1231764607 (.W 2147483647 [3, 5, 17, 14923]
    (.both 2147483647 (.W 4294967293 [3, 5, 17, 151, 33601] .L))) (.W 2147483647 [3, 5, 17, 14923]
    (.B 2147483647 (.W 4294967293 [3, 5, 17, 33601] .L) .L)))) (.W 1231764607 [3] (.B 1231764607 (.W
    2147483647 [3, 17, 14923] (.B 2147483647 (.W 4294967293 [3, 5, 17, 151, 33601] .L) .L)) (.W
    2147483647 [3, 17, 14923] (.B 2147483647 (.W 4294967293 [3, 5, 17, 33601] .L) .L))))))))) (.W
    246042613 [3, 7, 11, 19] (.W 492085225 [3, 5, 7] (.W 984170449 [3, 5, 11, 233] .L))))))))
    (window75 (window81 (.B 76985287 (.W 123021307 [] (.B 123021307 (.W 246042613 [3, 7, 11, 19, 43,
    367] (.W 492085225 [3, 5, 7, 239] (.W 984170449 [3, 5, 7, 233] .L))) (.W 246042613 [3, 7, 11,
    19, 43, 367] (.W 492085225 [3, 5, 7] .L)))) (.W 123021307 [] (.B 123021307 (.W 246042613 [3, 7,
    11, 19, 367] (.W 492085225 [3, 5, 7, 239] .L)) (.W 246042613 [3, 7, 11, 19, 367] (.W 492085225
    [3, 5, 7] .L))))))))) (window64 (.B 33554167 (window67 (.B 41007103 (window69 (.B 47868203 (.W
    76985287 [3, 17] (.B 76985287 .U (.W 153970573 [3, 5, 7, 19] (.W 191472811 [3] (.B 191472811 .U
    (.W 382945621 [3, 5, 7, 307] (.W 765891241 [3, 5, 233] (.W 1073733343 [11] (.B 1073733343 (.W
    1231764607 [3] (.B 1231764607 (window105 (.B 2147483647 (.W 4294967293 [3, 151, 4549] (.W
    8589934585 [3, 5, 7, 17, 9241] (.W 17179869169 [3, 5, 7, 163] .L))) (.W 4294967293 [3, 151,
    4549] (.W 8589934585 [3, 5, 7, 17] .L)))) (window105 (.B 2147483647 (.W 4294967293 [3, 4549] (.W
    8589934585 [3, 5, 7, 17, 113, 9241] .L)) (.W 4294967293 [3, 4549] (.W 8589934585 [3, 5, 7, 17,
    113] .L)))))) (.W 1231764607 [3] (.B 1231764607 (window105 (.B 2147483647 (.W 4294967293 [3, 5,
    151, 4549] (window124 .L)) (.W 4294967293 [3, 5, 151, 4549] (window121 .L)))) (window105 (.B
    2147483647 (.W 4294967293 [3, 5, 4549] (.W 8589934585 [3, 5, 7, 113, 9241] .L)) (.W 4294967293
    [3, 5, 4549] .L)))))))))))))) (.W 76985287 [3, 5, 11, 13, 17, 83, 1201, 7669] (.B 76985287 (.W
    100663097 [5, 13, 6761] (.B 100663097 (.W 201326193 [3, 7, 11, 43] (.W 402652385 [3, 5, 7, 307]
    (.W 805304769 [3, 5, 43, 233] (.W 1073733343 [3, 19] (.B 1073733343 (.W 2147466685 [3, 5, 197,
    14923] (.W 2147483647 [5] (.B 2147483647 (window120 (.W 8589934585 [3, 5, 7, 17, 23, 9241] (.W
    17179869169 [3, 5, 7] (.W 25769752831 [3, 5] (.both 25769752831 (.W 51539505661 [3, 5, 7, 31,
    283] .L)))))) (window120 (.W 8589934585 [3, 5, 7, 17, 23] (.W 17179869169 [3, 5, 7] .L)))))) (.W
    2147466685 [3, 5, 197, 14923] (window103 (.B 2147483647 (window120 (.W 8589934585 [3, 5, 7, 23,
    9241] (.W 17179869169 [3, 5, 7, 17] .L))) (window120 (.W 8589934585 [3, 5, 7, 23] .L))))))))))
    (.W 201325001 [3, 5, 7, 11, 19, 43, 4219] (.B 201325001 (.W 402650001 [3, 5, 7, 307] (.W
    805300001 [3, 5, 233] (.W 805300003 [] (.B 805300003 (.W 1610600005 [3, 5, 19] (.W 2147483647
    [3, 5, 17, 14923] (.both 2147483647 (window120 .L)))) (.W 1610600005 [3, 5, 19] (.W 2147483647
    [3, 17, 14923] (.both 2147483647 (window120 .L)))))))) (.W 246042617 [5, 1223] (.B 246042617 (.W
    492085233 [3, 5, 7] (.W 984170465 [3, 5, 233] (.W 1073733343 [3, 7, 19] (.B 1073733343 (.W
    2147466685 [3, 14923] (.W 2147483647 [5, 17] (.both 2147483647 (.W 4294967293 [3, 5, 41, 379,
    33601] .L)))) (.W 2147466685 [3, 14923] .L))))) (.W 492085233 [3, 5, 7, 31, 103, 307, 2551,
    2749, 3149, 5011] (window96 (.B 765891263 (.W 1073733343 [] (.both 1073733343 (.W 2147466685 [3,
    5] .L))) (.W 805300007 [11, 37] (.B 805300007 (.W 1610600013 [3, 5, 19] .L) (.W 1073733343 [3,
    19, 53, 113, 677, 51349] (.B 1073733343 (.W 1610416127 [3, 5, 11] (.B 1610416127 .L (.W
    2147483647 [3, 5, 7, 17, 23, 14923] certificate86))) (.W 1610416127 [3, 5, 11] (.both 1610416127
    .L))))))))))))))) (.W 100663097 [5, 13, 6761] (.B 100663097 (.W 201326193 [3, 7, 11] (.W
    402652385 [3, 5, 7, 307] (.W 805304769 [3, 5, 43, 233] (.W 1073733343 [3, 19] (.B 1073733343 (.W
    1231764607 [3] (.both 1231764607 .L)) .L))))) (.W 201325001 [3, 5, 7, 11, 19, 107, 4219] (.B
    201325001 (.W 402650001 [3, 5, 7, 307] (.W 805300001 [3, 5, 233] .L)) (.W 246042617 [5, 17,
    1223] (.B 246042617 (.W 492085233 [3, 5, 7] (.W 984170465 [3, 5, 233] .L)) (.W 461911727 [3, 5,
    7, 31, 103, 307, 2551, 3149, 5011] certificate25))))))))))) (window69 (.B 47868203 (.W 76985287
    [3, 17] (.B 76985287 (.W 153970573 [3, 7, 19] (.W 191472811 [5, 43] (.B 191472811 (.W 382945621
    [3, 5] (.W 765891241 [3, 5, 17, 23, 233] (.W 1073733343 [3] (.B 1073733343 (.W 1531782487 [3]
    (.B 1531782487 (.W 2147483647 [5, 17] certificate86) .L)) (.W 1531782487 [3] (.both 1531782487
    .L)))))) (.W 382945621 [3, 5] (.W 765891241 [3, 5, 23, 233] (.W 1073733343 [11] (.both
    1073733343 .L))))))) (.W 153970573 [3, 7, 19] (.W 191472811 [3, 5] (.B 191472811 (.W 382945621
    [3, 5, 7] (.W 765891241 [3, 5, 17, 23, 233] .L)) (.W 382945621 [3, 5, 7] (.W 765891241 [3, 5,
    23, 233] .L))))))) (.W 76985287 [3, 5, 11, 13, 17, 83, 1201, 7669] (.B 76985287 (.W 100663097
    [3, 5, 13, 6761] (.B 100663097 (.W 201326193 [3, 5, 7, 11, 43] (.W 402652385 [3, 5, 7, 251] (.W
    805304769 [3, 5, 23, 43, 233] .L))) (.W 117014411 [5] (.B 117014411 (.W 234028821 [3, 7, 19, 43]
    (.W 468057641 [3, 5, 7] (.W 468057643 [] (.both 468057643 (.W 936115285 [3, 5, 233] .L))))) (.W
    201325001 [3, 5, 7, 11, 19, 43, 4219] (.B 201325001 (.W 402650001 [3, 5, 7, 251] (.W 805300001
    [3, 5, 23, 233] .L)) (.W 402650001 [3, 5, 7, 31, 103, 251, 839, 1223, 5011] (.W 765891263 [3, 5,
    7, 17, 19, 23, 233, 2551, 2749, 3149] (.both 765891263 .L))))))))) (.W 100663097 [3, 5, 13,
    6761] (.B 100663097 (.W 201326193 [3, 5, 7, 11] (.W 402652385 [3, 5, 7, 251] (.W 805304769 [3,
    5, 23, 43, 233] .L))) (.W 117014411 [5, 107] (.B 117014411 (.W 234028821 [3, 7, 19] (.W
    468057641 [3, 5, 7] .L)) (.W 201325001 [3, 5, 7, 11, 19, 4219] (.B 201325001 (.W 402650001 [3,
    5, 7, 251] .L) (.W 402650001 [3, 5, 7, 17, 31, 103, 251, 839, 1223, 5011] .L)))))))))))))
    (window67 (.B 41007103 (window69 (.B 47868203 (window81 (.B 76985287 (.W 153970573 [3, 5, 7, 19,
    367] (.W 191472811 [3, 43] (.B 191472811 (.W 382945621 [3, 307] (.W 765891241 [3, 5, 7, 17, 233]
    (.W 1531782481 [3, 5] .L))) (.W 382945621 [3, 307] (.W 765891241 [3, 5, 7, 233] .L))))) (.W
    153970573 [3, 5, 7, 19, 367] (.W 191472811 [3] (.B 191472811 (.W 382945621 [3, 7, 307] (.W
    765891241 [3, 5, 7, 17, 233] .L)) (.W 382945621 [3, 7, 307] (.W 765891241 [3, 5, 7, 233]
    .L))))))) (.W 76985287 [3, 5, 11, 13, 83, 1201, 2707, 7669] (.B 76985287 (window84 (.B 100663097
    (.W 201326193 [3, 7, 11, 43, 367] (.W 402652385 [3, 5, 7, 307] (.W 805304769 [3, 5, 7, 43, 233]
    .L))) (.W 201326193 [3, 5, 7, 11, 13, 19, 43, 367, 4219] (.W 246042617 [5, 1223] (.B 246042617
    (.W 492085233 [3, 5, 7] .L) (.W 492085233 [3, 5, 7, 31, 103, 307, 2551, 2749, 3149, 5011]
    .L)))))) (window84 (.B 100663097 (.W 201326193 [3, 7, 11, 367] (.W 402652385 [3, 5, 7, 307] .L))
    (.W 201326193 [3, 5, 7, 11, 13, 19, 107, 367, 4219] (.W 246042617 [5, 17, 1223] (.B 246042617
    (.W 492085233 [3, 5, 7] .L) (.W 461911727 [3, 5, 7, 31, 103, 307, 2551, 3149, 5011] (.both
    461911727 .L))))))))))) (window69 (.B 47868203 (window81 (.B 76985287 (.W 153970573 [3, 7, 19,
    367] (.W 191472811 [5, 43] (.both 191472811 (.W 382945621 [3] .L)))) (.W 153970573 [3, 7, 19,
    367] (.W 191472811 [3, 5] (.both 191472811 (.W 382945621 [3, 7] .L)))))) (.W 76985287 [3, 5, 11,
    13, 83, 1201, 2707, 7669] (.B 76985287 (.W 100663097 [3, 5, 13, 41, 6761] (.B 100663097 (.W
    201326193 [3, 5, 7, 11, 43, 367] (.W 402652385 [3, 5, 7, 251] .L)) (.W 117014411 [5] (.B
    117014411 (.W 234028821 [3, 7, 19, 43, 367] (.W 468057641 [3, 7] .L)) (.W 234028821 [3, 5, 7,
    11, 13, 19, 43, 367, 1223, 4219] (.W 468057641 [3, 5, 7, 31, 103, 251, 839, 2551, 2749, 3149,
    5011] .L)))))) (.W 100663097 [3, 5, 13, 41, 6761] (.B 100663097 (.W 201326193 [3, 5, 7, 11, 367]
    (.W 402652385 [3, 5, 7, 251] .L)) (.W 117014411 [5, 107] (.B 117014411 (.W 234028821 [3, 7, 19,
    367] .L) (.W 234028821 [3, 5, 7, 11, 13, 17, 19, 367, 1223, 4219] .L))))))))))))))))) (.W
    19502401 [3, 1571] (.B 19502401 (window65 (.B 33554167 (.W 67108333 [3, 5, 11, 19, 31, 1201,
    7669] (.W 76985287 [3, 5, 17] (.B 76985287 (.W 153970573 [3, 5, 7, 17, 6761] (.W 156019207 [43]
    (.B 156019207 (.W 201325001 [5] (.B 201325001 (.W 402650001 [3, 7, 41] (.W 805300001 [3, 5, 233]
    .L)) (.W 402650001 [3, 5, 7, 29, 41, 103, 1223] (.W 805300001 [3, 5, 7, 11, 233, 2749, 3149]
    .L)))) (.W 201325001 [5] (.B 201325001 (.W 402650001 [3, 7] .L) (.W 402650001 [3, 5, 7, 29, 103,
    1223] .L)))))) (.W 153970573 [3, 5, 7, 17, 107, 6761] (.W 156019207 [3] (.B 156019207 (.W
    201325001 [5] (.B 201325001 (.W 402650001 [3, 7, 41] .L) (.W 402650001 [3, 5, 7, 17, 29, 41,
    103, 1223] .L))) (.W 201325001 [5] (.B 201325001 (.W 402650001 [3, 7] .L) (.W 402650001 [3, 5,
    7, 17, 29, 103, 1223] .L))))))))) (.W 67108333 [3, 5, 11, 19, 31, 1201, 2707, 7669] (.W 76985287
    [3, 5] (.B 76985287 (.W 153970573 [3, 5, 7, 17, 41, 367, 6761] (.W 156019207 [43] (.both
    156019207 (.W 312038413 [3, 5, 7, 13, 29, 1223] .L)))) (.W 153970573 [3, 5, 7, 17, 41, 107, 367,
    6761] (.W 156019207 [3] (.both 156019207 (.W 312038413 [3, 5, 7, 13, 17, 29, 1223] .L)))))))))
    (window62 (.B 30755327 (window64 (.B 33554167 (.W 67108333 [3, 11, 31, 83] (.W 76985287 [3, 5,
    17] (.B 76985287 (.W 123021307 [] (.B 123021307 (.W 246042613 [3, 7, 11, 43] (.W 492085225 [3,
    5, 7, 239] .L)) (.W 246042613 [3, 7, 11, 43] (.W 492085225 [3, 5, 7] .L)))) (.W 123021307 []
    (.both 123021307 (.W 246042613 [3, 7, 11] .L)))))) (.W 67108333 [3, 11, 31, 83] (.W 76985287 [3,
    5] (.B 76985287 (.W 123021307 [] (.both 123021307 (.W 246042613 [3, 7, 11, 43, 367] .L))) (.W
    123021307 [] (.both 123021307 (.W 246042613 [3, 7, 11, 367] .L)))))))) (window64 (.B 33554167
    (window68 (.B 41007103 (window69 (.B 47868203 (.W 76985287 [3, 5, 17] (.B 76985287 (.W 153970573
    [3, 5, 7] (.W 191472811 [3, 43] (.both 191472811 (.W 382945621 [3, 5, 7, 307] .L)))) (.W
    153970573 [3, 5, 7] (.W 191472811 [3] (.both 191472811 (.W 382945621 [3, 5, 7, 307] .L)))))) (.W
    76985287 [3, 5, 11, 13, 17, 19, 83, 1201, 7669] (.B 76985287 (.W 153970573 [3, 5, 7, 11, 13, 17,
    6761] (.W 201325001 [3, 5, 43, 4219] (.B 201325001 (.W 402650001 [3, 5, 7, 307] .L) (.W
    246042617 [29, 1223] (.B 246042617 .L (.W 492085233 [3, 5, 7, 31, 103, 307, 2749, 3149, 5011]
    .L)))))) (.W 153970573 [3, 5, 7, 11, 13, 17, 107, 6761] (.W 201325001 [3, 5, 4219] (.B 201325001
    .L (.W 246042617 [17, 29, 1223] (.both 246042617 .L))))))))) (window69 (.B 47868203 (.W 76985287
    [3, 5, 17] (.B 76985287 (.W 153970573 [3, 7] (.W 191472811 [5, 43] (.B 191472811 (.W 382945621
    [3, 5, 7] .L) .L))) (.W 153970573 [3, 7] (.W 191472811 [3, 5] (.both 191472811 .L))))) (.W
    76985287 [3, 5, 11, 13, 17, 19, 83, 1201, 7669] (.B 76985287 (.W 117014411 [3, 5, 13, 17, 6761]
    (.B 117014411 (.W 234028821 [3, 7, 43] .L) (.W 201325001 [3, 5, 7, 11, 43, 4219] (.both
    201325001 .L)))) (.W 117014411 [3, 5, 13, 17, 107, 6761] (.B 117014411 (.W 234028821 [3, 7] .L)
    (.W 201325001 [3, 5, 7, 11, 4219] (.both 201325001 .L)))))))))) (window68 (.B 41007103 (window69
    (.B 47868203 (.W 76985287 [3, 5] (.B 76985287 (.W 153970573 [3, 5, 7, 367] (.W 191472811 [3, 43]
    (.both 191472811 .L))) (.W 153970573 [3, 5, 7, 367] .L))) (.W 76985287 [3, 5, 11, 13, 19, 83,
    1201, 2707, 7669] (.B 76985287 (.W 153970573 [3, 5, 7, 11, 13, 17, 41, 367, 6761] (.W 246042617
    [3, 5, 13, 29, 43, 1223, 4219] (.both 246042617 .L))) (.W 153970573 [3, 5, 7, 11, 13, 17, 41,
    107, 367, 6761] (.W 246042617 [3, 5, 13, 17, 29, 1223, 4219] (.both 246042617 .L)))))))
    (window69 (.B 47868203 (.W 76985287 [3, 5] (.both 76985287 (.W 153970573 [3, 7, 367] .L))) (.W
    76985287 [3, 5, 11, 13, 19, 83, 1201, 2707, 7669] (.B 76985287 (.W 117014411 [3, 5, 13, 17, 41,
    6761] (.B 117014411 (.W 234028821 [3, 7, 43, 367] .L) (.W 234028821 [3, 5, 7, 11, 13, 29, 43,
    367, 1223, 4219] .L))) (.W 117014411 [3, 5, 13, 17, 41, 107, 6761] (.B 117014411 .L (.W
    234028821 [3, 5, 7, 11, 13, 17, 29, 367, 1223, 4219] .L))))))))))))))))) (window54 (.B 16777183
    (window61 (.B 19502401 (window65 (.B 33554167 (.W 67108333 [5, 11, 29, 31, 131, 1201, 7669] (.W
    100663097 [3, 17, 6761] (.B 100663097 (.W 153970591 [3, 7] (.B 153970591 (.W 156019207 [] (.both
    156019207 (.W 312038413 [3, 5, 7, 23] .L))) .L)) (.W 153970591 [3, 5, 7, 19] (.both 153970591
    certificate15))))) (.W 67108333 [5, 11, 29, 31, 131, 1201, 2707, 7669] (.W 100663097 [3, 41,
    6761] (.B 100663097 (.W 153970591 [3, 7, 367] certificate93) (.W 153970591 [3, 5, 7, 19, 367]
    certificate93)))))) (window62 (.B 30755327 (window64 (.B 33554167 (.W 67108333 [3, 5, 11, 31,
    83, 131] (.W 123021307 [3, 17] (.both 123021307 certificate76))) (.W 67108333 [3, 5, 11, 31, 83,
    131] (.W 123021307 [3] (.both 123021307 .L))))) (window64 (.B 33554167 (.W 41007103 [3, 5, 31,
    131] (.B 41007103 (window69 (.B 47868203 (.W 95736405 [3, 5, 17] (.W 153970591 [3, 7, 19]
    certificate93)) (.W 95736405 [3, 5, 11, 13, 17, 29, 83, 1201, 7669] (.W 100663097 [5, 13, 6761]
    (.B 100663097 (.W 153970591 [3, 7, 11] certificate93) (.W 153970591 [3, 5, 7, 11, 19]
    certificate93)))))) (window69 (.B 47868203 (.W 95736405 [3, 17] (.W 153970591 [3, 7, 19]
    certificate93)) (.W 95736405 [3, 5, 11, 13, 17, 29, 83, 1201, 7669] (.W 100663097 [5, 13, 6761]
    (.B 100663097 (.W 153970591 [3, 7, 11] certificate93) (.W 117014411 [5, 7] (.B 117014411 .L
    certificate76))))))))) (.W 41007103 [3, 5, 31, 131] (.B 41007103 (window69 (.B 47868203 (.W
    95736405 [3, 5] (.W 153970591 [3, 7, 19, 367] certificate93)) (.W 95736405 [3, 5, 11, 13, 29,
    83, 1201, 2707, 7669] (window84 (.B 100663097 (.W 153970591 [3, 7, 11, 367] certificate93) (.W
    153970591 [3, 5, 7, 11, 19, 367] certificate93)))))) (window69 (.B 47868203 (.W 95736405 [3] .L)
    (.W 95736405 [3, 5, 11, 13, 29, 83, 1201, 2707, 7669] (window84 (.both 100663097 .L)))))))))))))
    (window61 (.B 19502401 (window65 (.B 33554167 (.W 67108333 [3, 11, 19, 29, 31, 131, 1201, 7669]
    (.W 134216665 [3, 5, 7, 17, 6761] .L)) (.W 67108333 [3, 11, 19, 29, 31, 131, 1201, 2707, 7669]
    (.W 134216665 [3, 5, 7, 17, 41, 6761] .L)))) (window62 (.B 30755327 (window64 (.B 33554167 (.W
    67108333 [3, 11, 31, 83, 131] (.W 123021307 [3, 5, 17] (.both 123021307 .L))) (.W 67108333 [3,
    11, 31, 83, 131] (.W 123021307 [3, 5] (.both 123021307 .L))))) (window64 (.B 33554167 (.W
    41007103 [3, 31, 131] (.both 41007103 certificate36)) (.W 41007103 [3, 31, 131] (.both 41007103
    certificate37)))))))))))) (.W 9623161 [3, 5, 7, 13, 23, 47] (window54 (.B 16777183 (.W 19502401
    [3, 37] (.B 19502401 (.W 33554167 [3, 5, 7, 19, 787] (.B 33554167 (.W 67108333 [3, 5, 11, 31,
    47, 1201, 7669] .L) (.W 67108333 [3, 5, 11, 31, 47, 1201, 2707, 7669] .L))) (.W 30755327 [3, 5,
    7, 11, 19, 43, 787] (.B 30755327 (window64 (.both 33554167 (window75 .L))) (window64 (.B
    33554167 (window67 (.both 41007103 certificate52)) (window67 (.B 41007103 (window69 (.B 47868203
    .L (.W 95736405 [3, 5, 11, 13, 47, 83, 1201, 2707, 7669] .L))) certificate77)))))))) (.W
    19502401 [3, 37] (.B 19502401 (.W 33554167 [3, 5, 7, 19, 787] (.B 33554167 (.W 67108333 [3, 11,
    19, 31, 47, 1201, 7669] .L) (.W 67108333 [3, 11, 19, 31, 47, 1201, 2707, 7669] .L))) (.W
    30755327 [3, 5, 7, 11, 19, 43, 787] (.B 30755327 (window64 (.both 33554167 (.W 67108333 [3, 11,
    31, 83] .L))) (window64 (.B 33554167 (window68 (.both 41007103 certificate77)) (window68 (.B
    41007103 certificate77 .L))))))))))))) (.W 4811581 [3, 5] (.B 4811581 (window42 (.B 9623161
    (window53 (.B 16777183 (.W 19502401 [3, 1571] (.B 19502401 (.W 39004801 [3, 5, 19, 31, 233, 787]
    (.W 67108351 [5, 11, 97, 1201, 7669] certificate87)) (.W 30755327 [3, 11, 19, 43, 233, 787] (.B
    30755327 (.W 61510653 [3, 5, 31] .L) (window67 (.B 41007103 (window69 (.B 47868203 (.W 67108351
    [] certificate87) (.W 67108351 [3, 5, 11, 13, 83, 97, 1201, 7669] certificate87))) (window69 (.B
    47868203 .L (.W 67108351 [3, 5, 11, 13, 83, 97, 1201, 7669] certificate87))))))))) (.W 19502401
    [3, 1571] (.B 19502401 (.W 39004801 [3, 5, 19, 31, 233, 787] (.W 67108351 [5, 11, 19, 97, 1201,
    7669] certificate87)) (.W 30755327 [3, 5, 11, 19, 43, 233, 787] (.B 30755327 (.W 61510653 [3, 5,
    31] .L) (window67 (.B 41007103 (window69 (.B 47868203 .L (.W 67108351 [3, 5, 11, 13, 19, 83, 97,
    1201, 7669] certificate87))) certificate77)))))))) (window53 (.B 16777183 (window61 (.B 19502401
    (.W 39004801 [3, 5, 19, 31, 131, 233, 787] (.W 67108351 [11, 29, 97, 1201, 7669] certificate87))
    (.W 30755327 [3, 5, 11, 19, 43, 233, 787] (.B 30755327 (.W 61510653 [3, 5, 31, 131] .L) (.W
    41007103 [3, 5, 31, 131] (.both 41007103 certificate77)))))) (window61 (.B 19502401 (.W 39004801
    [3, 5, 19, 31, 131, 233, 787] .L) (.W 30755327 [3, 5, 11, 19, 43, 233, 787] (.B 30755327 (.W
    61510653 [3, 5, 31, 131] .L) (.W 41007103 [3, 5, 31, 131] (.both 41007103 .L)))))))))) (window42
    (window53 (.B 16777183 (.W 19502401 [3, 37] (.B 19502401 (.W 39004801 [3, 5, 7, 19, 31, 233,
    787] .L) (.W 30755327 [3, 7, 11, 19, 43, 233, 787] (.both 30755327 .L)))) (.W 19502401 [3, 37]
    (.B 19502401 (.W 39004801 [3, 5, 7, 19, 31, 233, 787] .L) (.W 30755327 [3, 5, 7, 11, 19, 43,
    233, 787] (.both 30755327 .L)))))))))))))
    [2405791, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [2562943, 1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2562943 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk15 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [2405791, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2562943) : False := by
  by_cases hp : 2562943 ∈ P
  · exact frontierChunk13 C (incl hs hp (by decide))
  · exact frontierChunk14 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk16 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [2405791, 524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2405791) : False := by
  exact frontierChunk15 C (extend (F := []) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk17 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [2405791, 1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2405791) : False := by
  exact sound C
    (window26 (.B 2562943 (.W 3145721 [11, 61, 113] (.B 3145721 (.W 4194271 [7] (.B 4194271 (.W 8388541
    [3, 5, 7] (.W 9623167 [7, 47] (.B 9623167 (.W 19246333 [3, 5, 19, 1531] (.W 33554167 [3, 5,
    1259, 2357] (.B 33554167 (window75 (.W 134216665 [3, 5, 11, 17] (.W 201326143 [3, 7] (.B
    201326143 (.W 402652285 [3, 5, 7, 13, 29] (.W 805304569 [3, 5, 233] (.W 1073733343 [3, 19]
    (.both 1073733343 .L)))) (.W 402652285 [3, 5, 7, 13, 29] (.W 805304569 [3, 5, 233] .L))))))
    (window75 (.W 134216665 [3, 5, 11] (.W 201326143 [3, 7, 367] (.both 201326143 (.W 402652285 [3,
    5, 7, 13, 29] .L)))))))) (.W 19246333 [3, 5, 19, 1531] (.W 33554167 [3, 5, 2357] (.B 33554167
    (.W 67108333 [3, 5, 7, 11, 31, 83] (.W 134216665 [3, 5, 7, 11, 17] .L)) (.W 67108333 [3, 5, 7,
    11, 31, 83] (.W 134216665 [3, 5, 7, 11] .L)))))))) (.W 8388541 [3, 5, 7] (window47 (.B 9623167
    (window60 (.W 38492665 [3, 5, 31, 1259, 2357] certificate75)) (window60 (.W 38492665 [3, 5, 31,
    2357] (.W 67108351 [3, 5, 7, 11, 83] certificate87)))))))) (.W 4194271 [7, 13, 67] (.B 4194271
    (.W 8388541 [3, 5, 7, 13, 23] (window46 (.B 9623167 (window51 (.B 15377657 (.W 16777183 [3, 5,
    1531] (.B 16777183 (.W 33554167 [3, 5, 1259] (.B 33554167 (.W 67108333 [3, 5, 11, 31, 59, 83]
    (.W 134216665 [3, 5, 11, 17] .L)) (.W 67108333 [3, 5, 11, 31, 59, 83] .L))) (.W 33554167 [3, 5,
    1259] (.both 33554167 (.W 67108333 [3, 11, 31, 59, 83] .L))))) (.W 16777183 [3, 5, 1531] (.B
    16777183 (.W 33554167 [3, 5, 11, 19, 43, 787, 1259, 2357] (.B 33554167 (.W 47868203 [3, 5, 31]
    (.B 47868203 (.W 95736405 [3, 5, 17] .L) (.W 95736405 [3, 5, 7, 11, 13, 17, 83, 163, 1201, 7669]
    .L))) (.W 47868203 [3, 5, 31] (.B 47868203 (.W 95736405 [3, 5] .L) (.W 95736405 [3, 5, 7, 11,
    13, 83, 163, 1201, 2707, 7669] .L))))) (.W 33554167 [3, 5, 11, 19, 43, 787, 1259, 2357] (.B
    33554167 (.W 47868203 [3, 31] (.B 47868203 .L (.W 95736405 [3, 5, 7, 11, 13, 17, 19, 83, 163,
    1201, 7669] .L))) (.W 47868203 [3, 31] (.B 47868203 .L (.W 95736405 [3, 5, 7, 11, 13, 19, 83,
    163, 1201, 2707, 7669] .L))))))))) (.W 15377657 [3, 5, 11, 17, 31, 47] (.B 15377657 (.W 16777183
    [3, 5, 1531] (.B 16777183 (window64 (.both 33554167 (.W 67108333 [3, 5, 7, 11, 31, 59, 83] .L)))
    (window64 (.both 33554167 (.W 67108333 [3, 7, 11, 31, 59, 83] .L))))) (.W 16777183 [3, 5, 1531]
    (.B 16777183 (.W 33554167 [3, 5, 11, 13, 19, 43, 787, 2357] (.both 33554167 (.W 47868203 [3, 5,
    7, 31] (.both 47868203 .L)))) (.W 33554167 [3, 5, 11, 13, 19, 43, 787, 2357] (.both 33554167 (.W
    47868203 [3, 7, 31] (.both 47868203 .L))))))))))) (.W 8388541 [3, 5, 7, 13, 23, 1873] (window47
    (.B 9623167 (window51 (.B 15377657 (window55 (.both 16777183 (.W 33554365 [3, 5, 1259] .L)))
    (window55 (.both 16777183 (.W 33554365 [3, 5, 11, 19, 43, 233, 787, 1259, 2357] .L))))) (.W
    15377657 [3, 5, 11, 17, 31, 47] (.B 15377657 (window55 (.both 16777183 (.W 33554365 [3, 5] .L)))
    (window55 (.both 16777183 (.W 33554365 [3, 5, 11, 13, 19, 43, 233, 787, 2357] .L)))))))))))) (.W
    3145721 [11, 61, 113] (.B 3145721 (.W 4194271 [7] (.B 4194271 (.W 8388541 [3, 7] (.W 9623167 [7,
    47] (.B 9623167 (.W 19246333 [3, 5, 19, 1531] (.W 19502401 [1259] (.B 19502401 (window63 (.both
    33554167 (.W 67108333 [3, 5, 11, 31] .L))) (window64 (.B 33554167 (window68 (.B 41007103 (.W
    82014205 [3, 5, 11, 17, 83] .L) .L)) (window68 (.both 41007103 .L))))))) (.W 19246333 [3, 5, 19,
    1531] (window61 (.B 19502401 certificate78 (window64 certificate88))))))) (.W 8388541 [3, 7]
    (window47 (.B 9623167 (window60 (.W 19502401 [1259] (.B 19502401 (.W 39004801 [3, 31] .L) (.W
    39004801 [3, 5, 31] .L)))) (window60 (window61 (.B 19502401 .L (.W 39004801 [3, 5, 7, 31]
    .L))))))))) (.W 4194271 [5, 7, 13, 67] (.B 4194271 (.W 8388541 [3, 5, 7, 13, 23] (window46 (.B
    9623167 (window54 (.both 16777183 certificate16)) (.W 16777183 [3, 5, 7, 11, 17, 31, 47, 1531]
    (.both 16777183 certificate17))))) (.W 8388541 [3, 5, 7, 13, 23, 1873] (window47 (.B 9623167
    (window53 (.both 16777183 (.W 19502401 [3, 1259] (.both 19502401 .L)))) (.W 16777183 [3, 5, 7,
    11, 17, 31, 47, 71, 1531] (.B 16777183 (window61 (.both 19502401 .L)) .L)))))))))))
    [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [2405791, 1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2405791 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk18 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2405791) : False := by
  by_cases hp : 2405791 ∈ P
  · exact frontierChunk16 C (incl hs hp (by decide))
  · exact frontierChunk17 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk19 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 2097145) : False := by
  exact frontierChunk18 C (extend (F := [3, 7]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk20 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048573, 1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 1048573) : False := by
  exact frontierChunk19 C (extend (F := [3, 7, 23, 59, 71, 1109]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk21 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 1048573) : False := by
  by_cases hp : 1048573 ∈ P
  · exact frontierChunk12 C (incl hs hp (by decide))
  · exact frontierChunk20 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk22 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [1048447, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 1048447) : False := by
  exact frontierChunk21 C (extend (F := [13]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk23 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 1048447) : False := by
  by_cases hp : 1048447 ∈ P
  · exact frontierChunk11 C (incl hs hp (by decide))
  · exact frontierChunk22 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk24 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [524287, 131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 524287) : False := by
  exact frontierChunk23 C (extend (F := [5, 7]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk25 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [524287, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 524287) : False := by
  exact sound C
    (.W 1048447 [5, 7] (.B 1048447 (.W 2096893 [3, 7, 13, 59, 71, 1109] (.B 2096893 (window19 (.B
    2405791 (window26 (.B 2562943 (window32 (.B 4194271 (.W 4811581 [3] (.B 4811581 (.W 9623161 [3,
    5, 7, 47] (.B 9623161 (window49 (.B 12581357 (.W 25162713 [3, 5, 1571, 2357] (window63 (.B
    33554167 (.W 67108333 [3, 31, 61, 83] (.W 76985287 [3, 17] (.both 76985287 (.W 153970573 [3, 5,
    7] .L)))) (.W 67108333 [3, 31, 61, 83] (window81 (.both 76985287 (.W 153970573 [3, 5, 7, 367]
    .L))))))) (.W 15377657 [11] (.B 15377657 (.W 30755313 [3, 5, 7, 1571] (window63 (.B 33554167 (.W
    67108333 [3, 5, 31, 59, 83] (.W 76985287 [3, 17] (.both 76985287 (.W 153970573 [3, 7] .L)))) (.W
    67108333 [3, 5, 31, 59, 83] (window81 (.both 76985287 (.W 153970573 [3, 7, 367] .L))))))) (.W
    30755313 [3, 5, 7, 11, 19, 1571, 2357] (window64 (.B 33554167 (.W 67108333 [3, 5, 7, 13, 31, 83,
    7669] (.W 76985287 [3, 17] (.B 76985287 (.W 153970573 [3, 5, 7, 17, 37] .L) (.W 153970573 [3, 5,
    7, 17, 37, 107] .L)))) (.W 67108333 [3, 5, 7, 13, 31, 83, 2707, 7669] (window81 (.both 76985287
    .L)))))))))) (window49 (.B 12581357 (.W 25162713 [3, 5, 2357] (window63 (.both 33554167 (.W
    67108333 [3, 31, 61, 83, 131] .L)))) (.W 15377657 [11] (.B 15377657 (.W 30755313 [3, 5, 7]
    (window63 (.both 33554167 (.W 67108333 [5, 31, 59, 83, 131] .L)))) (.W 30755313 [3, 5, 7, 11,
    19, 2357] (window64 (.B 33554167 (.W 67108333 [3, 5, 7, 13, 29, 31, 83, 131, 7669] .L) (.W
    67108333 [3, 5, 7, 13, 29, 31, 83, 131, 2707, 7669] .L)))))))))) (.W 9623161 [3, 5, 7, 47]
    (window49 (.B 12581357 (.W 25162713 [3, 5, 37, 2357] certificate78) (.W 15377657 [5, 11] (.B
    15377657 (.W 30755313 [3, 5, 7, 37] .L) (.W 30755313 [3, 5, 7, 11, 19, 37, 2357] .L)))))))) (.W
    4811581 [3] (.B 4811581 (.W 9623161 [3, 5, 47, 1873] (.B 9623161 (window49 (.B 12581357 (.W
    25162713 [3, 5, 71, 1571, 2357] (.W 50325425 [3, 31] .L)) (.W 15377657 [5, 11] (.B 15377657 (.W
    30755313 [3, 5, 7, 71, 1571] (.W 61510625 [3, 31] .L)) (.W 30755313 [3, 5, 7, 11, 19, 71, 233,
    1571, 2357] (.W 61510625 [3, 5, 13, 31, 97, 7669] .L)))))) (window49 (.B 12581357 (.W 25162713
    [3, 5, 71, 2357] (.W 50325425 [3, 31, 131] .L)) (.W 15377657 [5, 11] (.B 15377657 (.W 30755313
    [3, 5, 7, 71] .L) (.W 30755313 [3, 5, 7, 11, 19, 71, 233, 2357] .L))))))) (.W 9623161 [3, 5, 47,
    1873] (window49 (.B 12581357 (.W 25162713 [3, 5, 37, 71, 2357] .L) (.W 15377657 [5, 11] (.B
    15377657 (.W 30755313 [3, 5, 7, 37, 71] .L) (.W 30755313 [3, 5, 7, 11, 19, 37, 71, 233, 2357]
    .L)))))))))) (window32 (.B 4194271 (.W 4811581 [3] (.B 4811581 (.W 9623161 [3, 5, 7, 23, 47] (.B
    9623161 (.W 12581357 [5, 31] (.B 12581357 (.W 19502401 [3, 5, 1571] (.both 19502401
    certificate78)) (.W 19502401 [3, 5, 7, 11, 1571] certificate20))) (.W 12581357 [5, 31] (.B
    12581357 (.W 19502401 [3, 5] (.both 19502401 certificate78)) (.W 19502401 [3, 5, 7, 11]
    certificate20))))) (.W 9623161 [3, 5, 7, 23, 47] (.W 12581357 [3, 5, 31] (.B 12581357 (.W
    19502401 [3, 5, 37] (.both 19502401 .L)) (.W 19502401 [3, 5, 7, 11, 37] (.both 19502401
    .L))))))) (.W 4811581 [3] (.B 4811581 (.W 9623161 [3, 5, 23, 47, 1873] (.B 9623161 (.W 12581357
    [5, 31] (.B 12581357 (.W 19502401 [3, 5, 71, 1571] (.both 19502401 .L)) (.W 19502401 [3, 5, 7,
    11, 71, 1571] (.both 19502401 .L)))) (.W 12581357 [5, 31] (.B 12581357 (.W 19502401 [3, 5, 71]
    (.both 19502401 .L)) (.W 19502401 [3, 5, 7, 11, 71] (.both 19502401 .L)))))) (.W 9623161 [3, 5,
    23, 47, 1873] (.W 12581357 [3, 5, 31] (.B 12581357 (.W 19502401 [3, 5, 37, 71] (.both 19502401
    .L)) (.W 19502401 [3, 5, 7, 11, 37, 71] (.both 19502401 .L))))))))))) (window26 (.B 2562943 (.W
    4194271 [5, 7, 11, 13, 67, 113] (.B 4194271 (window39 (.W 9623167 [7, 47] (.B 9623167 (window49
    (.B 12581357 (.W 25162713 [3, 5, 1259, 2357] .L) (.W 15377657 [11] (.B 15377657 (.W 30755313 [3,
    5, 7, 1259] .L) (.W 30755313 [3, 5, 7, 11, 19, 1259, 2357] .L))))) (window49 (.B 12581357 (.W
    25162713 [3, 5, 2357] .L) (.W 15377657 [11, 17] (.B 15377657 (.W 30755313 [3, 5, 7] .L) (.W
    30755313 [3, 5, 7, 11, 13, 19, 2357] .L)))))))) (.W 8388541 [3, 5, 1873] (window47 (.B 9623167
    (window49 (.B 12581357 (.W 25162713 [3, 5, 71, 1259, 2357] .L) (.W 15377657 [5, 11] (.both
    15377657 .L)))) (window49 (.B 12581357 (.W 25162713 [3, 5, 71, 2357] .L) (.W 15377657 [5, 11,
    17] (.both 15377657 .L))))))))) (.W 4194271 [5, 7, 11, 13, 67, 113] (.B 4194271 (.W 8388541 [3,
    5, 23] (.W 9623167 [7, 47] (.B 9623167 (.W 12581357 [5, 31] (.B 12581357 .L (.W 19502401 [3, 5,
    7, 11, 1259] (.both 19502401 .L)))) (.W 12581357 [5, 31] (.both 12581357 .L))))) (.W 8388541 [3,
    5, 23, 1873] (window47 (.both 9623167 (.W 12581357 [5, 31] (.both 12581357 .L)))))))))))
    (window19 (.B 2405791 (window26 (.B 2562943 (.W 4194271 [3, 7, 11, 13, 113] (.B 4194271 (.W
    4811581 [3] (.B 4811581 (.W 6290681 [5] (.B 6290681 (window44 (.B 9623161 (.W 19246321 [3, 5]
    (.W 33554167 [3, 227, 1571, 2357] certificate88)) (.W 19246321 [3, 5] (.W 33554167 [3, 227,
    2357] certificate88)))) (.W 9623161 [3, 5, 7, 47] (.B 9623161 (.W 15377657 [3, 11, 19, 31] (.B
    15377657 (.W 30755313 [3, 5, 1571] .L) (.W 30755313 [3, 5, 11, 19, 113, 1571, 2357] .L))) (.W
    15377657 [3, 11, 19, 31] (.B 15377657 (.W 30755313 [3, 5] .L) (.W 30755313 [3, 5, 11, 19, 113,
    2357] .L))))))) (.W 6290681 [5] (.B 6290681 (.W 12581361 [3, 7, 47] (.W 25162721 [3, 5, 37,
    2357] .L)) (.W 12581361 [3, 5, 7, 31, 47] (.W 15377657 [5, 11, 19] (.B 15377657 .L (.W 30755313
    [3, 5, 7, 11, 19, 37, 113, 2357] .L)))))))) (.W 4811581 [3] (.B 4811581 (.W 6290681 [5] (.B
    6290681 (window45 (.both 9623161 (.W 19246321 [3, 5, 71] .L))) (.W 9623161 [3, 5, 47, 1873] (.B
    9623161 (.W 15377657 [3, 5, 11, 19, 31] (.B 15377657 (.W 30755313 [3, 5, 71, 1571] .L) (.W
    30755313 [3, 5, 11, 19, 71, 113, 233, 1571, 2357] .L))) (.W 15377657 [3, 5, 11, 19, 31] (.both
    15377657 .L)))))) (.W 6290681 [5] (.B 6290681 (.W 12581361 [3, 47] (.W 25162721 [3, 5, 37, 71,
    2357] .L)) (.W 12581361 [3, 5, 31, 47, 1873] (.W 15377657 [5, 11, 19] (.both 15377657
    .L))))))))) (.W 4194271 [3, 5, 7, 11, 13, 113] (.B 4194271 (.W 4811581 [3] (.B 4811581 (window38
    (.B 6290681 (window44 (.both 9623161 (.W 19246321 [3, 5] .L))) (.W 9623161 [3, 5, 7, 23, 47]
    (.both 9623161 (.W 19246321 [3, 5, 7, 11, 19, 31] .L))))) (window38 (.B 6290681 (.W 12581361 [3,
    5, 7, 47] .L) (.W 12581361 [3, 5, 7, 23, 31, 47] .L))))) (.W 4811581 [3] (.B 4811581 (window38
    (.B 6290681 (window45 (.both 9623161 (.W 19246321 [3, 5, 71] .L))) (.W 9623161 [3, 5, 23, 47,
    1873] (.both 9623161 (.W 19246321 [3, 5, 7, 11, 19, 31, 71] .L))))) (window38 (.B 6290681 (.W
    12581361 [3, 5, 47] .L) (.W 12581361 [3, 5, 23, 31, 47, 1873] .L))))))))) (window26 (.B 2562943
    (.W 4194271 [3, 7, 11, 13, 67, 113] (.B 4194271 (window38 (.B 6290681 (window46 (.both 9623167
    (.W 19246333 [3, 5] .L))) (.W 9623167 [3, 5, 7, 47] (.B 9623167 (.W 15377657 [3, 11, 19, 31]
    (.both 15377657 .L)) (.W 15377657 [3, 11, 17, 19, 31] (.both 15377657 .L)))))) (window38 (.B
    6290681 (window47 (.B 9623167 (.W 19246333 [3, 5, 71] .L) .L)) (.W 9623167 [3, 5, 47, 1873] (.B
    9623167 (.W 15377657 [3, 5, 11, 19, 31] (.both 15377657 .L)) .L)))))) (.W 4194271 [3, 5, 7, 11,
    13, 67, 113] (.B 4194271 (window38 (.B 6290681 (window46 (.both 9623167 .L)) (.W 9623167 [3, 5,
    7, 23, 47] (.both 9623167 .L)))) (window38 (.B 6290681 (window47 (.both 9623167 .L)) (.W 9623167
    [3, 5, 23, 47, 1873] (.both 9623167 .L)))))))))))) (.W 2096893 [3, 7, 13, 23, 59, 71, 1109]
    (window19 (.B 2405791 (window26 (.B 2562943 (.W 4194271 [7, 11, 13, 61, 113] (.B 4194271 (.W
    4811581 [3] (.both 4811581 (.W 9623161 [3, 5, 7, 13, 47] .L))) (.W 4811581 [3] (.both 4811581
    (.W 9623161 [3, 5, 7, 13, 47, 1873] .L))))) (.W 4194271 [5, 7, 11, 13, 61, 113] (.B 4194271 (.W
    4811581 [3] (.both 4811581 (.W 9623161 [3, 5, 7, 13, 23, 47] .L))) (.W 4811581 [3] (.both
    4811581 (window42 .L))))))) (window26 (.B 2562943 (.W 4194271 [7, 11, 13, 61, 67, 113] (.B
    4194271 (.W 8388541 [3, 5, 7, 13] .L) (.W 8388541 [3, 5, 7, 13, 1873] .L))) (.W 4194271 [5, 7,
    11, 13, 61, 67, 113] (.B 4194271 (.W 8388541 [3, 5, 7, 13, 23] .L) (.W 8388541 [3, 5, 7, 13, 23,
    1873] .L))))))))))
    [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [524287, 262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 524287 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk26 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 524287) : False := by
  by_cases hp : 524287 ∈ P
  · exact frontierChunk24 C (incl hs hp (by decide))
  · exact frontierChunk25 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk27 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 524221) : False := by
  exact frontierChunk26 C (extend (F := [3]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk28 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [262111, 160183, 36037, 16381, 15583, 9397, 73, 5] 262111) : False := by
  exact frontierChunk27 C (extend (F := [3, 11]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk29 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [160183, 36037, 16381, 15583, 9397, 73, 5] 262111) : False := by
  by_cases hp : 262111 ∈ P
  · exact frontierChunk10 C (incl hs hp (by decide))
  · exact frontierChunk28 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk30 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [160183, 36037, 16381, 15583, 9397, 73, 5] 160183) : False := by
  exact frontierChunk29 C (extend (F := [23]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk31 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 160183) : False := by
  by_cases hp : 160183 ∈ P
  · exact frontierChunk9 C (incl hs hp (by decide))
  · exact frontierChunk30 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [131071, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 131071) : False := by
  exact frontierChunk31 C (extend (F := [53]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [160183, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [131071, 36037, 16381, 15583, 9397, 73, 5] 160183) : False := by
  exact sound C
    (.W 262111 [23] (.B 262111 (window2 (.B 524221 .U (window3 (.B 524287 .U (.W 1048573 [3, 5, 7] (.W
    1281463 [3] (.B 1281463 .U (.W 2405791 [3, 5, 7, 13, 59, 71, 1109] (.B 2405791 (.W 3844391 [3,
    7, 13, 113] (.B 3844391 .U (window35 (.B 4811581 .U (.W 9623161 [3, 5, 17, 47, 131, 137] (.W
    15377567 [3, 5, 11, 31] (.B 15377567 (.W 30755133 [3, 5, 37] (.W 61510265 [3, 31, 761] (.W
    123020529 [3, 7, 13, 83] .L))) (.W 30755133 [3, 5, 7, 11, 19, 37, 79] (.W 61510265 [3, 5, 13,
    23, 31, 47, 761, 7669] (.W 61510271 [] (.B 61510271 (.W 123020541 [3, 13, 83] .L) (.W 100650623
    [3, 5, 13, 83] (.both 100650623 .L))))))))))))) (.W 3844391 [3, 7, 13, 67, 113] (.B 3844391 (.W
    7688781 [3, 7] (.W 9623167 [3, 47, 137] (.B 9623167 (window50 (.B 15377563 (.W 30755125 [3, 5,
    1259] (.W 61510249 [3, 5, 31, 761] (.W 123020497 [3, 5, 83] .L))) (.W 30755125 [3, 5, 1259] (.W
    61510249 [3, 31, 761] .L)))) (window50 (.B 15377563 (.W 30755125 [3, 5] (.W 61510249 [3, 5, 7,
    31, 761] .L)) (.W 30755125 [3, 5] (.W 61510249 [3, 7, 31, 761] .L))))))) (.W 7688781 [3, 5, 7,
    17] (.W 9623167 [3, 47, 131, 137] (.B 9623167 (.W 15377567 [3, 11, 31] (.B 15377567 (.W 30755133
    [3, 5, 1259] .L) (.W 30755133 [3, 5, 11, 19, 79, 1259] .L))) (.W 15377567 [3, 11, 17, 31] (.B
    15377567 (.W 30755133 [3, 5] .L) (.W 30755133 [3, 5, 11, 13, 19, 79] .L)))))))))))))))))
    (window2 (window4 (.B 524287 (.W 1048447 [3, 5, 7] (.B 1048447 (.W 1048573 [] (.B 1048573 (.W
    1281463 [3] (.B 1281463 .U (.W 2096893 [3, 5, 59, 71, 1109] (.B 2096893 (.W 2405791 [5, 7] (.B
    2405791 .U (.W 3844391 [3, 13, 67, 113] (.B 3844391 .U (.W 6291437 [3, 5, 7] (.B 6291437 .U (.W
    9623167 [3, 5, 7, 47, 131] (.B 9623167 (window49 (.B 12581357 .U (.W 15377567 [5, 11] (.B
    15377567 .U (.W 30755133 [3, 5, 7, 11, 13, 19, 79, 1259] (.W 61510265 [3, 5, 13, 31, 53, 163,
    7669] (.W 61510271 [] (.B 61510271 .U (.W 123020541 [3, 5, 17, 19, 83, 139] (.W 123020543 [] (.B
    123020543 .U (.W 156018241 [3, 7, 13] (.B 156018241 .U (.W 230956007 [3, 5, 11, 1223, 4219] (.B
    230956007 .U (.W 246041087 [] (.B 246041087 .U (.W 492082173 [3, 5, 7, 13, 29, 31, 967, 3149]
    (.W 984164345 [3, 5, 7, 13, 37, 47, 233, 1151, 7681, 51349] (.W 1968328689 [3, 5, 7, 19, 31,
    157, 349, 691] (.W 2147477503 [3, 7, 11] (.B 2147477503 (window102 (.B 2147483647 (.W 3220827647
    [3, 43, 47] (.B 3220827647 (.W 5248876543 [3, 5, 7, 9241] (.B 5248876543 (.W 10497753085 [3, 7]
    (.W 20995506169 [3, 5, 7, 29] .L)) (.W 10497753085 [3, 7, 31] .L))) (.W 5248876543 [3, 5, 7, 11,
    23, 157, 431, 9241, 21407] (.B 5248876543 (.W 8169495127 [5, 101, 127] (.B 8169495127 (.W
    16338990253 [3, 5, 7, 11, 31, 43, 109] .L) (.W 12883310591 [3, 5, 7, 23, 199] (.both 12883310591
    .L)))) (.W 8169495127 [5, 101, 127] (.B 8169495127 (.W 16338990253 [3, 7, 11, 31, 43, 47, 109]
    .L) (.W 12883310591 [3, 7, 23, 31, 199] (.both 12883310591 .L)))))))) (.W 3220827647 [3, 43, 47]
    (.B 3220827647 (.W 5248876543 [3, 5, 7] (.B 5248876543 (.W 10497753085 [3, 7] .L) (.W
    10497753085 [3, 7, 31] .L))) (.W 5248876543 [3, 5, 7, 11, 23, 157, 431, 21407] (.both 5248876543
    (.W 8169495127 [5, 101, 127] (.both 8169495127 .L)))))))) (window102 (.B 2147483647 (.W
    3220827647 [3, 5, 43, 47] (.B 3220827647 (.W 5248876543 [3, 5, 7, 19, 9241] certificate53) (.W
    5248876543 [3, 5, 7, 11, 19, 23, 157, 431, 9241, 21407] (.B 5248876543 (.W 6442432511 [5, 47,
    127] (.B 6442432511 (.W 8169495127 [] (.both 8169495127 .L)) (.W 8169495127 [5, 101] (.B
    8169495127 .L (.W 12883310591 [3, 5, 7, 23, 199, 12227] (.both 12883310591 .L)))))) (.W
    6442432511 [5, 47, 127] (.B 6442432511 (.W 8169495127 [] (.both 8169495127 .L)) (.W 8169495127
    [5, 101] (.both 8169495127 .L)))))))) (.W 3220827647 [3, 5, 43, 47] (.B 3220827647 (.W
    5248876543 [3, 5, 7, 19] certificate53) (.W 5248876543 [3, 5, 7, 11, 19, 23, 157, 431, 21407]
    (.both 5248876543 (.W 6442432511 [5, 47, 127] (.both 6442432511 .L))))))))))))))))))))))))))))))
    (window49 (.B 12581357 (.W 25162713 [3, 5, 79] (.W 50325425 [3, 5, 7, 31] (.W 100650849 [3, 5,
    7, 61, 83] (.W 156018241 [3, 7, 13] (.B 156018241 (.W 312036481 [3, 13] (.W 624072961 [3, 5, 11,
    233, 5683] .L)) (.W 312036481 [3, 5, 13] (.W 624072961 [3, 5, 7, 11, 233] .L))))))) (.W 15377567
    [5, 11, 17] (.B 15377567 (.W 30755133 [3, 5, 7] (.W 61510265 [3, 5, 7, 31] (.W 123020529 [3, 5,
    7, 83] (.W 246041057 [3, 7, 13] (.W 492082113 [3, 5, 13, 281] .L))))) (.W 30755133 [3, 5, 7, 11,
    13, 19, 79] (.W 61510265 [3, 5, 7, 13, 31, 53, 2671, 7669] (.W 61510271 [] (.B 61510271 (.W
    123020541 [3, 5, 7, 83] (.W 246041081 [3, 7, 13] .L)) (.W 123020541 [3, 5, 7, 17, 19, 83] (.W
    123020543 [] (.B 123020543 (.W 246041085 [3, 7, 13] .L) (.W 156018241 [3, 7, 13] (.both
    156018241 .L))))))))))))))))))))) (.W 2405791 [5, 7] (.B 2405791 (.W 3844391 [3, 13, 113] (.B
    3844391 .U (window35 (.B 4811581 .U (.W 6290681 [5] (.B 6290681 (.W 12581361 [3, 7, 47] (.W
    25162721 [3, 5, 37, 79] (.W 50325441 [3, 5, 31, 227] (.W 100650881 [3, 5, 13, 83] (.W 156018241
    [3, 5, 7, 13] (.B 156018241 (.W 312036481 [3, 17] (.W 624072961 [3, 5, 71, 233, 5683] (.W
    1231764991 [3] (.B 1231764991 (.W 2147477503 [5, 7] (.B 2147477503 (window102 (.B 2147483647 (.W
    4294967293 [3, 5, 11] (.W 8589934585 [3, 11, 23, 9241] (.W 17179869169 [3, 7, 29, 83857] .L)))
    (.W 4294967293 [3, 5, 11] (.W 8589934585 [3, 11, 23] (.W 17179869169 [3, 7, 29, 83857] .L)))))
    (window102 (.B 2147483647 (.W 4294967293 [3, 11] (.W 8589934585 [3, 5, 11, 23, 9241] (.W
    17179869169 [3, 7, 83857] .L))) (.W 4294967293 [3, 11] (.W 8589934585 [3, 5, 11, 23] .L))))))
    (.W 2147477503 [5, 7] (.B 2147477503 (window102 (.B 2147483647 (window109 (.W 8589934585 [3, 11,
    23, 419, 9241] .L)) (window109 (.W 8589934585 [3, 11, 23, 419] .L)))) (window102 (.B 2147483647
    (.W 4294967293 [3] (.W 8589934585 [3, 5, 11, 23, 419, 9241] .L)) (.W 4294967293 [3] (.W
    8589934585 [3, 5, 11, 23, 419] .L)))))))))) (.W 312036481 [3, 5, 17] (.W 624072961 [3, 5, 7, 71,
    233] (.W 1231764991 [3, 7, 19] (.both 1231764991 (.W 2147477503 [3, 5] (.both 2147477503
    .L)))))))))))) (.W 6291437 [] (.B 6291437 (.W 12582873 [3, 5, 47] (.W 25165745 [3, 5, 37, 79]
    (.W 50331489 [3, 19, 29, 31] (.W 100662977 [3, 5, 13, 83] (.W 156018241 [3, 5, 7, 11] (.B
    156018241 (.W 312036481 [3, 17] (.W 402651967 [5683] (.B 402651967 (.W 805303933 [3, 7, 233] (.W
    1231764991 [3, 7] (.B 1231764991 .U (.W 2147483647 [3, 5, 7] (.B 2147483647 .U (window109 (.W
    8588877823 [3, 23, 419] (.B 8588877823 .U (.W 17177755645 [3, 7, 37] (.W 19708239871 [3] (.B
    19708239871 (.W 39416479741 [3, 5, 31, 3391] (.W 78832959481 [3, 5, 4937] (.W 137422045183 [3,
    7] (.B 137422045183 (.W 206157807103 [3, 223, 619] (.both 206157807103 (.W 412315614205 [3, 5,
    13] .L))) (.W 206157807103 [3, 223, 619] (.both 206157807103 (.W 412315614205 [3, 13] .L)))))))
    (.W 39416479741 [3, 5, 31, 3391] (.W 78832959481 [3, 5] (.W 137422045183 [3, 7, 17] (.both
    137422045183 .L))))))))))))))) (.W 805303933 [3, 7, 233] (.W 1231764991 [3] (.B 1231764991 (.W
    2147483647 [5, 7, 113] (.B 2147483647 (.W 4294967293 [3, 11] (.W 6442431487 [3, 23, 9241] (.B
    6442431487 (.W 8588877823 [] (.B 8588877823 (.W 12884862973 [3, 7, 83857] (.both 12884862973 (.W
    25769725945 [3, 5, 3391] .L))) (.W 12884862973 [3, 7, 83857] (.B 12884862973 (.W 25769725945 [3,
    5, 3391] .L) .L)))) (.W 8588877823 [] (.both 8588877823 (.W 17177755645 [3, 7, 83857] .L))))))
    (.W 4294967293 [3, 11] (.W 6442431487 [3, 23] (.both 6442431487 certificate79))))) (.W
    2147483647 [5, 7, 113] (.B 2147483647 (.W 4294967293 [3] (.W 6442431487 [3, 23, 419, 9241]
    (.both 6442431487 certificate79))) (.W 4294967293 [3] (.W 6442431487 [3, 23, 419] (.both
    6442431487 .L))))))))))) (.W 312036481 [3, 5, 17] (.W 402651967 [3, 7] (.B 402651967 (.W
    805303933 [3, 7, 233] (.W 1231764991 [3, 7, 19] (.B 1231764991 (window104 (.both 2147483647 (.W
    4294967293 [3, 5, 11, 17, 47] .L))) (window104 (.both 2147483647 (.W 4294967293 [3, 5, 17, 47,
    113] .L)))))) (.W 805303933 [3, 7, 233] (.W 1231764991 [3, 7, 19] (.both 1231764991 (.W
    2147483647 [3, 5, 113] certificate86))))))))))))) (.W 12582873 [3, 5, 7, 19, 31, 47, 131] (.W
    15377567 [5, 11] (.B 15377567 (.W 30755133 [3, 5, 37] (.W 61510265 [3, 5, 29, 31] (.W 123020529
    [3, 7, 13, 83] (.W 246041057 [3, 5, 7, 13] .L)))) (.W 30755133 [3, 5, 7, 11, 13, 19, 37, 79,
    113] (.W 61510265 [3, 5, 13, 29, 31, 47, 53, 7669] (.W 61510271 [] (.B 61510271 (.W 123020541
    [3, 13, 83] .L) (.W 123020541 [3, 5, 11, 13, 19, 83, 17291] .L)))))))))))))))) (.W 3844391 [3,
    13, 67, 113] (.B 3844391 (.W 7688781 [3, 7] (.W 9623167 [3, 5, 7, 47] (.B 9623167 (window50
    (.both 15377563 certificate80)) (window50 (.both 15377563 (.W 30755125 [3, 5] (.W 61510249 [3,
    5, 7, 29, 31] .L))))))) (.W 6290681 [3, 5, 7] (.B 6290681 (window46 (.B 9623167 (.W 19246333 [3,
    5] (.W 38492665 [3, 5, 31, 79, 227, 1259] (.W 76985329 [3, 83] .L))) (.W 19246333 [3, 5] (.W
    38492665 [3, 5, 31, 79, 227] .L)))) (.W 6291437 [] (.B 6291437 (.W 9623167 [3, 5, 47] (.B
    9623167 (.W 19246333 [3, 5] (.W 38492665 [3, 19, 29, 31, 79, 1259] (.W 76985329 [3, 83] .L)))
    (.W 19246333 [3, 5] (.W 38492665 [3, 19, 29, 31, 79] .L)))) (.W 9623167 [3, 5, 7, 47, 131] (.B
    9623167 (.W 15377567 [3, 5, 11, 19, 31] (.B 15377567 (.W 30755133 [3, 5, 1259] (.W 61510265 [3,
    5, 29, 31] .L)) (.W 30755133 [3, 5, 11, 13, 19, 79, 113, 1259] (.W 61510265 [3, 5, 13, 29, 31,
    53, 163, 7669] .L)))) (.W 15377567 [3, 5, 11, 17, 19, 31] (.B 15377567 (.W 30755133 [3, 5] .L)
    (.W 30755133 [3, 5, 11, 13, 19, 79, 113] .L))))))))))))))))) (.W 1281463 [3] (.B 1281463 (.W
    2096893 [3, 59, 71, 1109] (.B 2096893 (window19 (.B 2405791 .U (window28 (.B 3145721 .U (.W
    6291441 [3, 5, 7, 13, 67] (.W 9623167 [3, 5, 17, 23, 47] (.B 9623167 (.W 12581357 [7, 31] (.B
    12581357 (.W 16777183 [5] (.B 16777183 (.W 33554365 [3, 1259] (.W 67108729 [3, 5, 31, 61, 83]
    (.W 134217457 [3, 5] (.W 164027263 [3, 7, 19] (.both 164027263 (.W 328054525 [3, 5, 13, 29] (.W
    656109049 [3, 5, 233] .L))))))) (.W 33554365 [3, 1259] (.W 67108729 [3, 5, 31, 61, 83] (.W
    134217457 [3, 5] (.W 164027263 [3, 7] (.both 164027263 .L))))))) (.W 16777183 [5, 7, 11, 47] (.B
    16777183 (.W 33554365 [3, 5, 11, 19, 97, 1259] (.W 67108729 [3, 5, 13, 31, 83, 163, 7669, 10357]
    (.W 100663097 [3, 5, 17] (.B 100663097 (.W 164027263 [3, 7] (.both 164027263 .L)) (.W 164027263
    [3, 5, 7, 11, 19, 139] (.both 164027263 .L)))))) (.W 33554365 [3, 5, 11, 19, 97, 1259] (.W
    67108729 [3, 5, 13, 19, 31, 83, 163, 7669, 10357] (.W 134217457 [3, 5, 11, 17, 139] .L)))))))
    (.W 12581357 [7, 31] (.B 12581357 (.W 16777183 [5] (.B 16777183 (.W 33554365 [3] (.W 67108729
    [5, 7, 31, 61, 83] (.W 134217457 [3, 7] .L))) (.W 33554365 [3] (.W 67108729 [3, 5, 7, 31, 61,
    83] (.W 134217457 [3, 5, 7] .L))))) (.W 16777183 [5, 7, 11, 17, 47] (.B 16777183 (.W 33554365
    [3, 5, 11, 13, 19, 97] (.W 67108729 [5, 7, 13, 31, 83, 2671, 7669, 10357] (.W 100663097 [3, 5,
    7, 17] (.both 100663097 .L)))) (.W 33554365 [3, 5, 11, 13, 19, 97] (.W 67108729 [3, 5, 7, 13,
    19, 31, 83, 2671, 7669, 10357] .L))))))))))))) (window19 (.B 2405791 (window28 (.B 3145721
    (window35 (.B 4811581 .U (window43 (.W 19246321 [3, 5, 7, 19] (.W 38492641 [3, 29, 31, 37] (.W
    76985281 [3, 5, 83] (.W 153970561 [3, 5, 7, 13] (.W 164027263 [3] (.B 164027263 (.W 201326143 []
    (.B 201326143 (.W 402652285 [3, 5, 17] (window97 (.W 1231764991 [3, 7, 19] (.both 1231764991
    .L)))) (.W 402652285 [3, 5, 17] (.W 805304569 [3, 7, 233] (.W 1231764991 [3, 5, 7, 19] (.both
    1231764991 .L)))))) (.W 201326143 [] (.both 201326143 (.W 402652285 [3, 5, 17] (window97
    .L))))))))))))) (.W 4811581 [3, 5, 7, 13] (.B 4811581 (window38 (.B 6290681 .U (.W 9623161 [3,
    5, 17, 23, 47] (.B 9623161 (.W 16777183 [3, 5, 7, 11, 19, 31, 47] (.B 16777183 .U (.W 33554365
    [3, 5, 11, 19, 29, 97, 113, 1571] (.W 67108729 [3, 5, 13, 19, 31, 83, 7669, 10357] (.W 76985287
    [3, 5] (.B 76985287 (.W 153970573 [3, 5, 7, 11, 17, 17291] (.W 164027263 [43] (.B 164027263 (.W
    328054525 [3, 5, 7, 29, 1223, 1319, 4219] (.W 402603647 [5, 31] (.B 402603647 (.W 805207293 [3,
    5, 7, 233] (.W 1610414585 [3, 5, 7, 19] (.W 2147483647 [3, 19, 137] certificate86))) (.W
    805207293 [3, 5, 7, 37, 233, 2749, 3149] (.W 805304831 [5] (.B 805304831 (.W 1610609661 [3, 7,
    19] .L) (.W 1531966613 [3, 5, 7, 19, 53, 51349] (.B 1531966613 .L (.W 2147483647 [3, 5, 13, 17,
    19, 3929] certificate86))))))))) (.W 328054525 [3, 5, 7, 29, 1223, 1319, 4219] (.W 402603647 [3,
    31] (.B 402603647 (.W 805207293 [3, 5, 7, 233] (.W 1610414585 [3, 5, 7, 19] .L)) (.W 805207293
    [3, 5, 7, 37, 233, 2749, 3149, 3697] (.W 805304831 [5] (.B 805304831 (.W 1610609661 [3, 7, 19]
    .L) (.W 1531966613 [3, 5, 7, 13, 19, 53, 51349] (.both 1531966613 .L))))))))))) (.W 153970573
    [3, 5, 7, 11, 17, 107, 17291] (.W 164027263 [3] (.B 164027263 (.W 328054525 [3, 5, 7, 17, 29,
    1223, 1319, 4219] (.W 402603647 [5, 31] (.B 402603647 (.W 805207293 [3, 7, 233] .L) (.W
    461911727 [5, 3149] (.B 461911727 (.W 923823453 [3, 7, 233] .L) (.W 805304831 [3, 5, 7, 37, 233]
    (.both 805304831 .L))))))) (.W 328054525 [3, 5, 7, 17, 29, 1223, 1319, 4219] (.W 402603647 [3,
    31] (.B 402603647 (.W 805207293 [3, 5, 7, 233] .L) (.W 461911727 [5, 3149] (.B 461911727 (.W
    923823453 [3, 5, 7, 233] .L) (.W 805304831 [3, 5, 7, 37, 233, 3697] (.both 805304831
    .L)))))))))))))))) (.W 16777183 [3, 5, 7, 11, 19, 31, 47] (.B 16777183 (.W 33554365 [3, 5, 11,
    19, 29, 97, 113] (.W 67108729 [3, 5, 13, 29, 31, 83, 131, 7669, 10357] (.W 100663097 [3, 5,
    17291] (.B 100663097 (.W 153970591 [3, 5, 7] (.B 153970591 (.W 164027263 [] (.both 164027263 (.W
    328054525 [3, 5, 23] .L))) (.W 164027263 [] (.both 164027263 (.W 328054525 [3, 5] .L))))) (.W
    153970591 [3, 5, 7, 11, 19] (.B 153970591 (.W 164027263 [] (.both 164027263 (.W 328054525 [3, 5,
    23, 1223, 1319, 4219] .L))) (.W 164027263 [] (.both 164027263 (.W 328054525 [3, 5, 19, 1223,
    1319, 4219] .L))))))))) (.W 33554365 [3, 5, 11, 19, 29, 97, 113] (.W 67108729 [3, 5, 13, 19, 29,
    31, 83, 131, 7669, 10357] (.W 134217457 [3, 5, 7, 11, 17, 17291] .L))))))))) (window38 (.B
    6290681 (.W 12581361 [3, 7, 47] (window52 (.both 16777183 certificate81))) (.W 12581361 [3, 5,
    7, 17, 23, 31, 47] (.W 16777183 [3, 5, 11, 19, 47] (.B 16777183 (.W 33554365 [3, 7, 11, 19, 29,
    37, 97, 113] (.W 67108729 [3, 5, 13, 31, 47, 83, 7669, 10357] .L)) (.W 33554365 [3, 5, 7, 11,
    19, 29, 37, 97, 113] (.W 67108729 [3, 5, 13, 19, 31, 47, 83, 7669, 10357] .L)))))))))))
    (window28 (.B 3145721 (.W 6291441 [3, 7] (.W 9623167 [3, 5, 47] (.B 9623167 (.W 19246333 [3, 5,
    7, 19] (.W 38492665 [3, 29, 31, 1259] (.W 76985329 [3, 5, 83] .L))) (.W 19246333 [3, 5, 7, 19]
    (.W 38492665 [3, 29, 31] .L))))) (.W 6290681 [3, 5, 7, 13, 67] (.B 6290681 (window47 (.B 9623167
    (.W 16777183 [3, 5, 7] (.both 16777183 (.W 33554365 [3, 227, 1259] .L))) (.W 16777183 [3, 5, 7]
    (.both 16777183 (.W 33554365 [3, 227] .L))))) (.W 9623167 [3, 5, 17, 23, 47] (.B 9623167 (.W
    16777183 [3, 5, 7, 11, 19, 31, 47] (.B 16777183 (.W 33554365 [3, 11, 19, 29, 97, 113, 1259] .L)
    (.W 33554365 [3, 5, 11, 19, 29, 97, 113, 1259] .L))) (.W 16777183 [3, 5, 7, 11, 17, 19, 31, 47]
    (.B 16777183 (.W 33554365 [3, 11, 13, 19, 29, 97, 113] .L) (.W 33554365 [3, 5, 11, 13, 19, 29,
    97, 113] .L))))))))))))) (.W 2096893 [3, 5, 59, 71, 1109] (.B 2096893 (window19 (.B 2405791 (.W
    3145721 [3, 113] (.B 3145721 (window34 (.B 4811581 (window43 (.B 9623161 (.W 19246321 [3, 5, 7,
    19] (.W 38492641 [3, 31, 79, 1571] (.W 76985281 [3, 5, 83] (.W 76985287 [] (.B 76985287 (.W
    153970573 [3, 5, 7] (.W 156018241 [43] (.B 156018241 .U (.W 201326143 [3] (.B 201326143 .U (.W
    402652285 [3, 5, 7, 13] (window97 (.W 1610609137 [3, 5, 19] (.W 2147483647 [3, 7] (.B 2147483647
    (.W 4294967293 [3, 5, 47, 227, 379, 21407] (.W 5248876543 [3, 9241] (.B 5248876543 (.W
    8169495127 [3, 281] (.both 8169495127 (.W 16338990253 [3, 5, 7] .L))) (.W 8169495127 [3, 281]
    (.B 8169495127 (.W 16338990253 [3, 5, 7] .L) (.W 16338990253 [3, 5, 7, 31] .L)))))) (.W
    4294967293 [3, 5, 47, 227, 379, 21407] (.W 5248876543 [3] (.both 5248876543 (.W 8169495127 [3,
    281] (.both 8169495127 .L))))))))))))))) (.W 153970573 [3, 5, 7] (.W 156018241 [3] (.B 156018241
    (.W 201326143 [] (.B 201326143 (.W 402652285 [3, 7, 13, 5683] (.W 805304569 [3, 5, 233] (.W
    1231764607 [3, 5] (.B 1231764607 (.W 2147483647 [3, 7, 11] (.B 2147483647 (.W 4294967293 [3,
    151, 21407] (.W 8589934585 [3, 5, 23, 9241] .L)) (.W 4294967293 [3, 151, 21407] .L))) (.W
    2147483647 [3, 7, 11] (.B 2147483647 (.W 4294967293 [3, 21407] (.W 8589934585 [3, 5, 23, 113,
    9241] .L)) (.W 4294967293 [3, 21407] .L))))))) (.W 402652285 [3, 7, 13, 5683] (.W 805304569 [3,
    233] (.W 1231764607 [3, 5] (.both 1231764607 (.W 2147483647 [3, 7] certificate86))))))) (.W
    201326143 [3] (.B 201326143 (.W 402652285 [3, 5, 7, 13] (window97 (.W 1231764607 [3, 5, 19]
    (.both 1231764607 (.W 2147483647 [3, 5, 7, 11] certificate86))))) (.W 402652285 [3, 5, 7, 13]
    (.W 805304569 [3, 7, 233] (.W 1231764607 [3, 5, 19] (.both 1231764607 .L)))))))))))))) (.W
    19246321 [3, 5, 7, 19] (.W 38492641 [3, 31, 79] (.W 76985281 [3, 5, 83, 131] (.W 153970561 [3,
    5, 7] .L)))))) (window43 (.W 19246321 [3, 5, 7, 19] (.W 38492641 [3, 31, 37, 79] (.W 76985281
    [3, 5, 83] .L)))))) (.W 3844391 [13] (.B 3844391 (window34 (.B 4811581 (window45 (.B 9623161
    (window50 (.B 15377563 (window58 (.B 16777183 .U (.W 33554365 [3, 5, 1571] (window80 (.W
    76985287 [3, 5] (.B 76985287 .U (.W 153970573 [3, 7, 257] (.W 307941145 [3, 5, 7, 13] (.W
    615882289 [3, 5, 7, 233] (.W 1231764577 [3, 5, 19] (.W 1231764607 [] (.B 1231764607 (.W
    2147483647 [3, 7, 13, 19] (.B 2147483647 (.W 4294967293 [3, 5, 59, 151, 21407] .L) .L)) (.W
    2147483647 [3, 7, 13, 19] (.B 2147483647 (.W 4294967293 [3, 5, 59, 21407] .L) .L))))))))))))))
    (window58 (.B 16777183 (.W 33554365 [3, 1571] (window80 (window81 (.B 76985287 (.W 153970573 [3,
    7, 19] (.W 246041023 [43] (.B 246041023 .U (.W 492082045 [3, 5, 13] (.W 984164089 [3, 5, 233]
    (.W 1968328177 [3, 5, 19] (window106 (.B 2147483647 .U (.W 4294967293 [3, 5, 11, 379, 21407] (.W
    8169495127 [3, 11] (.B 8169495127 (.W 16338990253 [5, 7] (.W 32677980505 [3, 29] (.W 65355961009
    [3, 7, 31, 71, 33773] (.W 130711922017 [3, 5] .L)))) (.W 16338990253 [3, 5, 7] (.W 32677980505
    [3, 5, 7, 59, 521] (.W 65355961009 [3, 7, 11, 31, 71, 33773] .L)))))))))))))) (.W 153970573 [3,
    7, 19] (.W 246041023 [3] (.B 246041023 (.W 492082045 [3, 5, 7, 13] (.W 984164089 [3, 5, 233] (.W
    1231764607 [3, 5, 19] (.both 1231764607 (.W 2147483647 [3, 7, 17, 37] certificate86))))) (.W
    492082045 [3, 5, 7, 13] (.W 984164089 [3, 5, 233] (.W 1231764607 [3, 5, 19] (.both 1231764607
    .L))))))))))) (.W 33554365 [3, 1571] (window80 (.W 76985287 [3, 5] (.B 76985287 (.W 153970573
    [3, 7] (.W 246041023 [43] (.B 246041023 (.W 492082045 [3, 5, 7, 13] .L) .L))) (.W 153970573 [3,
    7] (.W 246041023 [3] (.both 246041023 .L))))))))))) (window50 (.B 15377563 (window58 (.B
    16777183 (.W 33554365 [3, 5] (.W 67108729 [3, 5, 31, 83, 131] (.W 134217457 [3, 257] (.W
    153970591 [7, 19] (.both 153970591 (.W 307941181 [3, 5, 13] .L)))))) (.W 33554365 [3, 5] (.W
    67108729 [3, 5, 31, 83, 131] (.W 134217457 [3, 5, 257] .L))))) (window58 (.B 16777183 (.W
    33554365 [3] (.W 67108729 [5, 31, 83, 131] (.W 134217457 [3] .L))) (.W 33554365 [3] (.W 67108729
    [3, 5, 31, 83, 131] (.W 134217457 [3, 5] .L))))))))) (window45 (.W 15377563 [3] (.B 15377563
    (window58 (.both 16777183 (.W 33554365 [3, 5, 37] (window80 .L)))) (window58 (.both 16777183 (.W
    33554365 [3, 37] (window80 .L))))))))) (window34 (.B 4811581 (.W 9623161 [3, 5, 23, 47, 131] (.B
    9623161 (window49 (.B 12581357 (.W 16777183 [5] (.B 16777183 (.W 33554365 [3, 79, 1571] (.W
    67108729 [3, 5, 31, 61, 83] (window81 (.B 76985287 (.W 153970573 [3, 5, 7, 19] .L) .L)))) (.W
    33554365 [3, 79, 1571] (.W 67108729 [3, 31, 61, 83] .L)))) (.W 15377567 [11, 47] (.B 15377567
    (window58 (.B 16777183 (.W 33554365 [3, 1571] (.W 67108729 [3, 5, 7, 31, 83] (window81 (.both
    76985287 .L)))) (.W 33554365 [3, 1571] (.W 67108729 [3, 5, 7, 31, 83] .L)))) (window58 (.B
    16777183 (.W 33554365 [3, 5, 11, 19, 79, 1571] (.W 61510271 [3, 5, 13, 31, 7669] (.both 61510271
    .L))) (.W 33554365 [3, 5, 11, 19, 79, 1571] (.W 61510271 [3, 5, 13, 19, 31, 7669] (.both
    61510271 .L))))))))) (window49 (.B 12581357 (.W 16777183 [5] (.B 16777183 (.W 33554365 [3, 79]
    (.W 67108729 [3, 5, 31, 61, 83, 131] .L)) (.W 33554365 [3, 79] (.W 67108729 [3, 31, 61, 83, 131]
    .L)))) (.W 15377567 [11, 47] (.B 15377567 (window58 (.B 16777183 (.W 33554365 [3] (.W 67108729
    [5, 7, 31, 83, 131] .L)) (.W 33554365 [3] (.W 67108729 [3, 5, 7, 31, 83, 131] .L)))) (window58
    (.B 16777183 (.W 33554365 [3, 5, 11, 19, 79] (.W 61510271 [3, 5, 13, 29, 31, 131, 7669] (.both
    61510271 .L))) (.W 33554365 [3, 5, 11, 19, 79] (.W 61510271 [3, 13, 19, 29, 31, 131, 7669]
    (.both 61510271 .L))))))))))) (.W 9623161 [3, 5, 23, 47, 131] (window49 (.B 12581357 (.W
    16777183 [5] (.both 16777183 (.W 33554365 [3, 37, 79] .L))) (.W 15377567 [5, 11, 47] (.B
    15377567 (window58 (.both 16777183 (.W 33554365 [3, 37] .L))) (window58 (.both 16777183 (.W
    33554365 [3, 5, 7, 11, 19, 37, 79] .L)))))))))))))) (.W 3145721 [3, 113] (.B 3145721 (.W 6291441
    [3, 5, 7] (window47 (.B 9623167 (.W 19246333 [3, 5, 7, 19] (.W 38492665 [3, 31, 79, 1259] .L))
    (.W 19246333 [3, 5, 7, 19] .L)))) (.W 3844391 [13, 67] (.B 3844391 (.W 7688781 [3, 5, 7]
    (window47 (.B 9623167 (window50 (.B 15377563 (window58 (.both 16777183 (.W 33554365 [3, 5, 1259]
    .L))) (window58 (.both 16777183 (.W 33554365 [3, 1259] .L))))) (window50 (.B 15377563 (window58
    (.both 16777183 (.W 33554365 [3, 5] .L))) (window58 (.both 16777183 (.W 33554365 [3] .L))))))))
    (.W 7688781 [3, 5, 7, 23] (.W 9623167 [3, 47, 131] (.B 9623167 (window49 (.B 12581357 (.W
    16777183 [5] (.B 16777183 (.W 33554365 [3, 79, 1259] .L) .L)) (.W 15377567 [11, 47] (.B 15377567
    (window58 (.B 16777183 (.W 33554365 [3, 1259] .L) .L)) (window58 (.B 16777183 (.W 33554365 [3,
    5, 11, 19, 79, 1259] .L) .L)))))) (window49 (.B 12581357 (.W 16777183 [5] (.both 16777183 .L))
    (.W 15377567 [11, 17, 47] (.both 15377567 .L))))))))))))) (window19 (.B 2405791 (.W 3145721 [3,
    113] (.B 3145721 (window35 (.B 4811581 (window43 (.B 9623161 (.W 19246321 [3, 5, 19] (.W
    38492641 [3, 29, 31, 79, 1571] .L)) (.W 19246321 [3, 5, 19] (.W 38492641 [3, 29, 31, 79] .L))))
    (window43 (.W 19246321 [3, 5, 19] .L)))) (.W 3844391 [13] (.B 3844391 (window34 (.B 4811581
    (window43 (.B 9623161 (window50 (.B 15377563 (window52 (.both 16777183 (.W 33554365 [3, 5, 29,
    1571] .L))) (window52 (.both 16777183 (.W 33554365 [3, 29, 1571] .L))))) (window50 (.B 15377563
    (window52 (.both 16777183 (.W 33554365 [3, 5, 29] .L))) (window52 (.both 16777183 (.W 33554365
    [3, 29] .L))))))) (window43 (.W 15377563 [3] (.B 15377563 (window52 (.both 16777183 (.W 33554365
    [3, 5, 29, 37] .L))) (window52 (.B 16777183 (.W 33554365 [3, 29, 37] .L) .L))))))) (window34 (.B
    4811581 (.W 6290681 [5] (.B 6290681 (window45 (.B 9623161 (window52 (.both 16777183 (.W 33554365
    [3, 79, 227, 1571] .L))) (window52 (.both 16777183 (.W 33554365 [3, 79, 227] .L))))) (.W 9623161
    [3, 5, 23, 47, 131] (.B 9623161 (.W 15377567 [3, 11, 19, 31, 47] (.B 15377567 (window52 (.both
    16777183 (.W 33554365 [3, 29, 1571] .L))) (window52 (.both 16777183 (.W 33554365 [3, 5, 11, 19,
    29, 79, 113, 1571] .L))))) (.W 15377567 [3, 11, 19, 31, 47] (.B 15377567 (window52 (.B 16777183
    (.W 33554365 [3, 29] .L) .L)) (window52 (.both 16777183 (.W 33554365 [3, 5, 11, 19, 29, 79, 113]
    .L))))))))) (.W 6290681 [5] (.B 6290681 (.W 12581361 [3, 47] (window52 (.both 16777183 .L))) (.W
    12581361 [3, 5, 23, 31, 47, 131] (.W 15377567 [5, 11, 19, 47] (.both 15377567 .L))))))))))) (.W
    3145721 [3, 113] (.B 3145721 (.W 6291441 [3, 5, 7] (.W 9623167 [3, 5, 47] (.both 9623167 (.W
    19246333 [3, 5, 19] .L)))) (.W 3844391 [13, 67] (.B 3844391 (.W 7688781 [3, 5, 7] (.W 9623167
    [3, 5, 47] (.both 9623167 certificate67))) (.W 6290681 [3, 5, 7] (.B 6290681 (window47 (.both
    9623167 (window52 (.both 16777183 .L)))) (.W 9623167 [3, 5, 23, 47, 131] (.B 9623167 (.W
    15377567 [3, 11, 19, 31, 47] (.both 15377567 .L)) (.W 15377567 [3, 11, 17, 19, 31, 47] (.both
    15377567 .L)))))))))))))))))) (.W 1048573 [] (.B 1048573 (.W 1281463 [3] (.B 1281463 (window18
    (.B 2405791 (.W 4811581 [3, 5, 7, 13, 61, 113] (.B 4811581 (.W 6291437 [3, 5, 13] (.B 6291437 .U
    (.W 9623161 [3, 5, 7, 17, 47] (.B 9623161 (.W 19246321 [3, 5, 7, 11, 31, 1531] (.W 38492641 [3,
    5, 11, 13, 19, 31, 43, 97, 787, 1571] (.W 47868203 [3, 5] (.B 47868203 (window81 (.B 76985287 .U
    (.W 153970573 [3, 7, 13] (.W 164027263 [3] (.B 164027263 (.W 191472811 [] (.B 191472811 .U (.W
    382945621 [3, 5, 7] (.W 765891241 [3, 5, 233] (.W 1231764607 [3, 11] (.B 1231764607 (.W
    2147477503 [3, 7] (.B 2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 151, 4549]
    (window125 (.W 17179869169 [3, 5, 7, 29, 163] .L))) (.W 4294967293 [3, 5, 151, 4549] (.W
    8589934585 [3, 5] (.W 17179869169 [3, 5, 7, 29, 163] .L))))) (window102 (.B 2147483647 (.W
    4294967293 [3, 151, 4549] (window125 (.W 17179869169 [3, 5, 7, 163] .L))) (.W 4294967293 [3,
    151, 4549] (.W 8589934585 [3, 5] .L)))))) (.W 2147477503 [3, 7] (.B 2147477503 (window102 (.B
    2147483647 (.W 4294967293 [3, 5, 4549] (.W 8589934585 [3, 5, 113, 9241] .L)) (.W 4294967293 [3,
    5, 4549] (.W 8589934585 [3, 5, 113] .L)))) (window102 (.B 2147483647 (.W 4294967293 [3, 4549]
    (.W 8589934585 [3, 5, 113, 9241] .L)) (.W 4294967293 [3, 4549] (.W 8589934585 [3, 5, 113]
    .L)))))))))))) (.W 191472811 [] (.B 191472811 (.W 382945621 [3, 7] (.W 765891241 [3, 5, 17, 233]
    (.W 1231764607 [3] (.B 1231764607 (.W 1531782487 [3] (.B 1531782487 (.W 2147477503 [] (.B
    2147477503 (window102 (.B 2147483647 (.W 4294967293 [5, 7, 31, 151] (.W 8589934585 [3, 9241] (.W
    17179869169 [3, 5, 7, 29] .L))) (.W 4294967293 [5, 7, 31, 151] (.W 8589934585 [3] .L))))
    (window102 (.B 2147483647 (.W 4294967293 [3, 7, 31, 151] (window125 (.W 17179869169 [3, 5, 7]
    .L))) (.W 4294967293 [3, 7, 31, 151] (.W 8589934585 [3, 5] .L)))))) (.W 2147477503 [] (.B
    2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 31, 151] (.W 8589934585 [3, 73, 9241]
    .L)) (.W 4294967293 [3, 5, 31, 151] (.W 8589934585 [3, 73] .L)))) (window102 (.B 2147483647 (.W
    4294967293 [3, 31, 151] (.W 8589934585 [3, 5, 73, 9241] .L)) (.W 4294967293 [3, 31, 151] (.W
    8589934585 [3, 5, 73] .L)))))))) (.W 1531782487 [3] (.B 1531782487 (.W 2147477503 [] (.B
    2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 7, 31] (.W 8589934585 [3, 113, 9241]
    .L)) (.W 4294967293 [3, 5, 7, 31] (.W 8589934585 [3, 113] .L)))) (window102 (.B 2147483647 (.W
    4294967293 [3, 7, 31] (.W 8589934585 [3, 5, 113, 9241] .L)) (.W 4294967293 [3, 7, 31] .L)))))
    (.W 2147477503 [] (.B 2147477503 (window102 (.B 2147483647 (.W 4294967293 [3, 5, 31] (.W
    8589934585 [3, 73, 113, 9241] .L)) (.W 4294967293 [3, 5, 31] .L))) (window102 (.B 2147483647 (.W
    4294967293 [3, 31] (.W 8589934585 [3, 5, 73, 113, 9241] .L)) (.W 4294967293 [3, 31]
    .L))))))))))) (.W 382945621 [3, 7] (.W 765891241 [3, 5, 233] (.W 1231764607 [3, 11] (.both
    1231764607 certificate68))))))))))) (.W 76985287 [3, 5, 11, 13, 53, 83, 1201, 7669, 10357] (.B
    76985287 (.W 153970573 [3, 5, 7, 11, 13, 19, 6761] (.W 164027263 [43] (.B 164027263 (.W
    328054525 [3, 5, 7, 1223, 4219] (.W 656109049 [3, 5, 31, 103, 233, 967, 2749, 3149, 5011] (.W
    765891263 [3] (.B 765891263 (.W 1531782525 [3, 7] .L) (.W 1531782525 [3, 7, 11, 19, 37, 47, 53,
    51349] .L))))) (.W 328054525 [3, 5, 7, 1223, 4219] (.W 656109049 [3, 5, 31, 103, 233, 967, 2749,
    3149, 3697, 5011] (.W 765891263 [5] (.B 765891263 (.W 1531782525 [3] .L) (.W 1531782525 [3, 7,
    11, 13, 19, 37, 47, 53, 51349] .L)))))))) (.W 153970573 [3, 5, 7, 11, 13, 19, 107, 6761] (.W
    164027263 [3] (.B 164027263 (.W 328054525 [3, 5, 7, 17, 1223, 4219] (.W 461911727 [5, 31, 103,
    967, 3149, 5011] certificate25)) (.W 328054525 [3, 5, 7, 17, 1223, 4219] (.W 461911727 [3, 31,
    103, 967, 3149, 5011] (.B 461911727 (.W 923823453 [3, 5, 233] .L) (.W 765891263 [3, 5, 233,
    3697] (.both 765891263 .L)))))))))))))) (.W 19246321 [3, 5, 7, 11, 31, 1531] (.W 38492641 [3, 5,
    11, 13, 19, 31, 43, 97, 787] (.W 47868203 [5, 131] (.B 47868203 (.W 95736405 [3] (.W 153970591
    [3, 7, 13] certificate93)) (.W 95736405 [3, 11, 13, 29, 53, 83, 1201, 7669, 10357] (.W 153970591
    [3, 5, 7, 11, 13, 19, 6761] certificate93)))))))))) (.W 6291437 [3, 5, 13] (.B 6291437 (.W
    12582873 [3, 7, 47] (.W 25165745 [3, 5, 37, 1531] (.W 50331489 [3, 5, 19, 31] (.W 100662977 [3,
    11, 13, 83] .L)))) (.W 12582873 [3, 5, 7, 17, 31, 47] (.W 25165745 [3, 5, 11, 37, 43, 787, 1531]
    (.W 47868203 [3, 5, 7, 13, 19, 31, 97] (.both 47868203 .L)))))))) (.W 4811581 [3, 5, 7, 13, 61,
    67, 113] (.W 6291437 [3, 5, 13] (.B 6291437 (window46 (.B 9623167 (.W 19246333 [3, 5, 7, 1531]
    (.W 38492665 [3, 5, 19, 31, 1259] .L)) (.W 19246333 [3, 5, 7, 1531] (.W 38492665 [3, 5, 19, 31]
    .L)))) (.W 9623167 [3, 5, 7, 17, 47] (.B 9623167 (.W 19246333 [3, 5, 7, 11, 31, 1531] (.W
    38492665 [3, 5, 11, 13, 19, 31, 43, 97, 787, 1259] .L)) (.W 19246333 [3, 5, 7, 11, 17, 31, 1531]
    (.W 38492665 [3, 5, 11, 13, 19, 31, 43, 97, 787] .L))))))))) (window18 (.B 2405791 (.W 3844391
    [3, 13, 61, 113] (.B 3844391 (window35 (.B 4811581 (window44 (.B 9623161 (window50 (.both
    15377563 (.W 30755125 [3, 5, 1531, 1571] .L))) (window50 (.both 15377563 (.W 30755125 [3, 5,
    1531] .L))))) (window44 (.W 15377563 [3] (.both 15377563 (.W 30755125 [3, 5, 37, 1531] .L))))))
    (window35 (.B 4811581 (.W 6291437 [5, 13] (.B 6291437 (window44 (.B 9623161 (.W 19246321 [3, 5,
    1531] (.W 38492641 [3, 5, 19, 31, 79, 1571] .L)) (.W 19246321 [3, 5, 1531] .L))) (.W 9623161 [3,
    5, 7, 47, 131] (.B 9623161 (.W 15377567 [3, 5, 11, 31] (.B 15377567 (.W 30755133 [3, 5, 1531,
    1571] .L) (.W 30755133 [3, 5, 11, 13, 19, 43, 79, 787, 1531, 1571] .L))) (.W 15377567 [3, 5, 11,
    31] (.B 15377567 (.W 30755133 [3, 5, 1531] .L) (.W 30755133 [3, 5, 11, 13, 19, 43, 79, 787,
    1531] .L))))))) (.W 6291437 [5, 13] (.B 6291437 (.W 12582873 [3, 7, 47] (.W 25165745 [3, 5, 37,
    79, 1531] .L)) (.W 12582873 [3, 5, 7, 31, 47, 131] (.W 15377567 [5, 11] (.both 15377567
    .L))))))))) (.W 3844391 [3, 13, 61, 67, 113] (.B 3844391 (.W 7688781 [3, 7] (window46 (.both
    9623167 certificate67))) (.W 6291437 [3, 5, 7, 13] (.B 6291437 (window46 (.both 9623167 (.W
    19246333 [3, 5, 1531] .L))) (.W 9623167 [3, 5, 7, 47, 131] (.B 9623167 (.W 15377567 [3, 5, 11,
    31] (.both 15377567 .L)) (.W 15377567 [3, 5, 11, 17, 31] (.both 15377567 .L)))))))))))) (.W
    1281463 [3] (.B 1281463 (.W 2405791 [3, 7, 23, 59, 71, 1109] (.B 2405791 (.W 3145721 [5, 61,
    113] (.B 3145721 (window35 (.B 4811581 (window44 (.B 9623161 (.W 19246321 [3, 5, 7, 19, 1531]
    (.W 38492641 [3, 5, 31, 1571] .L)) (.W 19246321 [3, 5, 7, 19, 1531] .L))) (window44 (.W 19246321
    [3, 5, 7, 19, 1531] .L)))) (.W 4811581 [3, 5, 7, 13] (.B 4811581 (.W 9623161 [3, 5, 7, 13, 17,
    23, 47] (.B 9623161 (window54 (.B 16777183 (.W 33554365 [3, 5, 11, 19, 43, 97, 787, 1571] .L)
    .L)) certificate82)) (.W 9623161 [3, 5, 7, 13, 17, 23, 47] certificate82))))) (.W 3145721 [5,
    61, 113] (.B 3145721 (.W 6291441 [3, 7] (window46 (.both 9623167 (.W 19246333 [3, 5, 7, 19,
    1531] .L)))) (.W 6291441 [3, 5, 7, 13, 67] (.W 9623167 [3, 5, 7, 17, 23, 47] (.B 9623167
    certificate82 .L))))))) (window18 (.B 2405791 (.W 3145721 [3, 61, 113] (.B 3145721 (window35
    (.both 4811581 (.W 9623161 [3, 5, 7, 47] .L))) (.W 3844391 [13] (.B 3844391 (window34 (.both
    4811581 (window44 .L))) (window34 (.both 4811581 (.W 9623161 [3, 5, 7, 13, 23, 47, 131]
    .L))))))) (.W 3145721 [3, 61, 113] (.B 3145721 (.W 6291441 [3, 5, 7] (window46 (.both 9623167
    .L))) (.W 3844391 [13, 67] (.B 3844391 (.W 7688781 [3, 5, 7] .L) (.W 7688781 [3, 5, 7, 13, 23]
    .L))))))))))))) (.W 1048447 [3, 5, 7] (.B 1048447 (.W 1281463 [3] (.B 1281463 (.W 2096893 [3,
    59, 71, 1109] (.B 2096893 (.W 2405791 [7] (.B 2405791 (.W 4811581 [3, 5, 7, 13, 113] (.both
    4811581 (.W 9623161 [3, 5, 17, 47] .L))) (.W 4811581 [3, 5, 7, 13, 67, 113] (.W 9623161 [3, 5,
    17, 47] .L)))) (.W 2405791 [7] (.B 2405791 (.W 4811581 [3, 5, 7, 13, 113] (.B 4811581 (window38
    (.B 6290681 (window45 (.both 9623161 .L)) (.W 9623161 [3, 5, 17, 47] (.both 9623161 .L))))
    (window38 (.both 6290681 .L)))) (.W 4811581 [3, 5, 7, 13, 67, 113] (window38 (.both 6290681
    .L))))))) (.W 2096893 [3, 5, 59, 71, 1109] (.B 2096893 (.W 2405791 [7] (.B 2405791 (.W 3844391
    [3, 13, 113] (.B 3844391 (window34 (.both 4811581 (window45 .L))) (window34 (.both 4811581 (.W
    9623161 [3, 5, 47, 131] .L))))) (.W 3844391 [3, 13, 67, 113] (.both 3844391 (.W 7688781 [3, 5,
    7] .L))))) (.W 2405791 [7] (.B 2405791 (.W 3844391 [3, 13, 113] (.B 3844391 (window35 (.both
    4811581 .L)) (window35 (.B 4811581 (.W 6290681 [5] (.both 6290681 .L)) .L)))) (.W 3844391 [3,
    13, 67, 113] (.B 3844391 .L (.W 6290681 [3, 5, 7] (.both 6290681 .L)))))))))) (.W 1281463 [3]
    (.B 1281463 (.W 2405791 [3, 7, 23, 59, 71, 1109] (.B 2405791 (.W 4811581 [3, 5, 7, 13, 61, 113]
    .L) (.W 4811581 [3, 5, 7, 13, 61, 67, 113] .L))) (window18 (.B 2405791 (.W 3844391 [3, 13, 61,
    113] (.both 3844391 .L)) (.W 3844391 [3, 13, 61, 67, 113] (.both 3844391 .L)))))))))))))
    [160183, 75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [131071, 36037, 16381, 15583, 9397, 73, 5] 160183 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [160183, 131071, 36037, 16381, 15583, 9397, 73, 5] 160183) : False := by
  exact sound C
    (.W 262111 [23] (.B 262111 (.W 524221 [3] (.B 524221 (window3 (.B 524287 (.W 1048573 [5, 7, 17] (.B
    1048573 (.W 2097145 [3, 7, 59, 71, 1109] (.W 2405791 [5, 7] (.B 2405791 (window26 (.B 2562943
    (.W 4811581 [3, 5, 7, 13, 41, 113] (.B 4811581 (.W 6291437 [5, 29] (.B 6291437 (window45 (.both
    9623161 (.W 19246321 [3, 5, 1447] .L))) (.W 9623161 [3, 5, 7, 47] (.B 9623161 (.W 15377657 [3,
    5, 7, 11, 31] (.B 15377657 (.W 30755313 [3, 5, 1447, 1571] .L) (.W 30755313 [3, 5, 11, 13, 19,
    31, 1447, 1571, 2357] .L))) (.W 15377657 [3, 5, 7, 11, 31] (.both 15377657 .L)))))) (.W 6291437
    [5, 29] (.B 6291437 (.W 12582873 [3, 47] (.W 25165745 [3, 5, 37, 1447, 2357] .L)) (.W 12582873
    [3, 5, 7, 31, 47] (.W 15377657 [5, 11] (.both 15377657 .L))))))) (.W 4811581 [3, 5, 7, 13, 41,
    113] (.B 4811581 (.W 6291437 [3, 5, 29] (.B 6291437 (window45 (.both 9623161 (.W 19246321 [3, 5,
    1447] .L))) (.W 9623161 [3, 5, 7, 23, 47] (.both 9623161 (.W 19246321 [3, 5, 7, 11, 31, 1447]
    .L))))) (.W 6291437 [3, 5, 29] (.B 6291437 (.W 12582873 [3, 5, 47] .L) (.W 12582873 [3, 5, 7,
    23, 31, 47] .L))))))) (window26 (.B 2562943 (.W 5125885 [3, 5, 7, 13, 41, 67, 113] (.W 6291437
    [5, 29] (.B 6291437 (window47 (.B 9623167 (.W 19246333 [3, 5, 1447] .L) .L)) (.W 9623167 [3, 5,
    7, 47] (.B 9623167 (.W 15377657 [3, 5, 7, 11, 31] (.both 15377657 .L)) .L))))) (.W 5125885 [3,
    5, 7, 13, 41, 67, 113] (.W 6291437 [3, 5, 29] (.B 6291437 (window47 (.both 9623167 .L)) (.W
    9623167 [3, 5, 7, 23, 47] (.both 9623167 .L)))))))))) (.W 2097145 [3, 7, 59, 71, 1109] (window19
    (.B 2405791 (window26 (.B 2562943 (window28 (.B 3145721 (.W 4811581 [3, 7, 41] (.both 4811581
    (window43 .L))) certificate38)) (window28 (.B 3145721 (.W 4811581 [3, 7, 41] (.both 4811581
    (window45 .L))) certificate38)))) (window26 (.B 2562943 (window28 (.B 3145721 (.W 6291441 [3, 5,
    7, 41] .L) (.W 6291441 [3, 5, 7, 13, 29, 41, 67] .L))) (window28 (.B 3145721 (.W 6291441 [3, 7,
    41] .L) (.W 6291441 [3, 5, 7, 13, 29, 41, 67] .L)))))))))) (.W 1048573 [5, 7, 17] (.W 2097145
    [3, 7, 59, 71, 1109] (.W 2405791 [7] (.B 2405791 (window26 (.both 2562943 (.W 4811581 [3, 5, 7,
    13, 41, 113] (.both 4811581 .L)))) (window26 (.both 2562943 (.W 5125885 [3, 5, 7, 13, 41, 67,
    113] .L))))))))) (window3 (.B 524287 (.W 1048573 [3, 5, 7] (.B 1048573 (.W 2097145 [3, 5, 7, 13,
    59, 71, 1109] (.W 2405791 [5, 7] (.B 2405791 (window26 (.B 2562943 (.W 4811581 [3, 7, 13, 113]
    (.both 4811581 certificate83)) certificate84)) (window26 (.B 2562943 (.W 5125885 [3, 7, 13, 67,
    113] .L) (.W 5125885 [3, 5, 7, 13, 67, 113] .L)))))) (.W 2097145 [3, 5, 7, 13, 59, 71, 1109]
    (window19 (.B 2405791 (window26 (.both 2562943 certificate18)) (window26 (.B 2562943 (.W 3145721
    [7, 113] (.B 3145721 (.W 6291441 [3, 5, 7] .L) (.W 6291441 [3, 5, 7, 13, 17, 67] .L))) (.W
    3145721 [7, 113] (.B 3145721 .L (.W 6291441 [3, 5, 7, 13, 17, 67] .L)))))))))) (.W 1048573 [3,
    5, 7] (.W 2097145 [3, 5, 7, 13, 59, 71, 1109] .L)))))) (.W 524221 [3] (window4 (.B 524287 (.W
    1048447 [5, 7] (.B 1048447 (.W 1048573 [] (.B 1048573 (.W 2096893 [3, 7, 59, 71, 1109] (.B
    2096893 (.W 2405791 [5, 7] (.B 2405791 (window26 (.both 2562943 certificate84)) (window26 (.B
    2562943 (.W 5125885 [3, 5, 7, 13, 67, 113] .L) .L)))) (.W 2405791 [5, 7] (.B 2405791 (window26
    (.B 2562943 (.W 4811581 [3, 7, 13, 113] (.both 4811581 .L)) .L)) .L)))) (.W 2096893 [3, 7, 59,
    71, 1109] (.B 2096893 (window19 (.both 2405791 .L)) .L)))) (.W 1048573 [] (.both 1048573 (.W
    2097145 [3, 7, 23, 59, 71, 1109] .L))))) (.W 1048447 [5, 7] (.B 1048447 (.W 2096893 [3, 7, 59,
    71, 1109] .L) (.W 2096893 [3, 7, 23, 59, 71, 1109] .L))))))))
    [75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [160183, 131071, 36037, 16381, 15583, 9397, 73, 5] 160183 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [131071, 36037, 16381, 15583, 9397, 73, 5] 160183) : False := by
  by_cases hp : 160183 ∈ P
  · exact frontierChunk33 C (incl hs hp (by decide))
  · exact frontierChunk34 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [131071, 36037, 16381, 15583, 9397, 73, 5] 131071) : False := by
  exact frontierChunk35 C (extend (F := [53]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 131071) : False := by
  by_cases hp : 131071 ∈ P
  · exact frontierChunk32 C (incl hs hp (by decide))
  · exact frontierChunk36 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [75181, 37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 75181) : False := by
  exact frontierChunk37 C (extend (F := [3]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [75181, 36037, 16381, 15583, 9397, 73, 5] 75181) : False := by
  exact sound C
    (.W 131071 [3] (.B 131071 (.W 160183 [3] (.B 160183 (.W 262111 [23] (.B 262111 (.W 524221 [3, 5, 7,
    11] (.B 524221 (window4 (.B 524287 (window6 (.B 1048573 (window11 (.B 1281463 (window24 (.W
    4194271 [5, 7, 11, 13, 41, 113] (.B 4194271 (window36 (.B 4811647 (.W 6291437 [3, 5, 29] (.B
    6291437 (.W 12582873 [3, 7, 37, 47] (.W 25165745 [3, 5, 1447] (.W 33554167 [3, 19] (.B 33554167
    (.W 67108333 [3, 5, 29, 31, 83] (.W 134216665 [3, 11, 17] (.W 164027263 [3, 7, 3701] (.both
    164027263 (.W 328054525 [3, 5, 17] .L))))) (.W 67108333 [3, 5, 29, 31, 83] (.W 134216665 [3, 11]
    (.W 164027263 [7, 367, 3701] (.B 164027263 (.W 328054525 [3, 5, 17] .L) .L)))))))) (.W 12582873
    [3, 5, 7, 17, 31, 37, 47] (.W 25165745 [3, 5, 11, 31, 1447] (.W 28869881 [13, 19] (.B 28869881
    (window63 (.B 33554167 (.W 67108333 [3, 5, 29, 31, 83] (.W 134216665 [3, 17, 179] .L)) (.W
    67108333 [3, 5, 29, 31, 83] (.W 134216665 [3, 179] .L)))) (.W 33554167 [3, 97] (.B 33554167 (.W
    67108333 [5, 13, 29, 31, 53, 83, 7669, 10357] (.W 134216665 [3, 5, 7, 11, 17, 19, 23] .L)) (.W
    67108333 [5, 13, 29, 31, 53, 83, 2707, 7669, 10357] (.W 134216665 [3, 5, 7, 11, 19, 23, 41]
    .L)))))))))) (.W 6291437 [3, 5, 29] (.B 6291437 (.W 12582873 [3, 7, 47] (.W 25165745 [3, 5, 7,
    1447] (.W 33554167 [3, 19] (.both 33554167 (.W 67108333 [3, 5, 7, 29, 31, 83] .L))))) (.W
    12582873 [3, 5, 7, 17, 31, 47, 107] (.W 14434943 [5, 11] (.B 14434943 (.W 28869885 [3, 5, 1447]
    (window63 (.both 33554167 (.W 67108333 [5, 29, 31, 83, 239] .L)))) (.W 28869885 [3, 5, 7, 11,
    13, 19, 31, 1447] (.W 33554167 [3, 97, 269] (.B 33554167 (.W 67108333 [3, 5, 7, 13, 29, 31, 53,
    83, 7669, 10357] .L) (.W 67108333 [3, 5, 7, 13, 29, 31, 53, 83, 2707, 7669, 10357] .L)))))))))))
    (window36 (.B 4811647 (.W 6291437 [3, 5, 29, 1873] (.B 6291437 (.W 12582873 [3, 7, 37, 47] (.W
    25165745 [3, 5, 71, 1447] (.W 50331489 [3, 5, 19, 31] .L))) (.W 12582873 [3, 5, 7, 17, 31, 37,
    47] (.W 25165745 [3, 5, 11, 31, 71, 233, 1447] (.W 28869881 [13, 19] (.B 28869881 (.W 57739761
    [3, 5, 31] .L) (.W 57739761 [3, 5, 13, 31, 53, 97, 7669] .L))))))) (.W 6291437 [3, 5, 29, 1873]
    (.B 6291437 (.W 12582873 [3, 7, 47] (.W 25165745 [3, 5, 7, 71, 1447] (.W 50331489 [3, 5, 7, 19,
    31] .L))) (.W 12582873 [3, 5, 7, 17, 31, 47, 107] (.W 14434943 [5, 11] (.B 14434943 (.W 28869885
    [3, 5, 71, 1447] .L) (.W 28869885 [3, 5, 7, 11, 13, 19, 31, 71, 233, 1447] .L)))))))))))
    (window24 (.W 3844391 [3, 5, 11, 13, 113] (.B 3844391 (.W 4194271 [7, 41] (.B 4194271 (window36
    (.B 4811647 (window48 (.W 15377563 [37] (.both 15377563 (.W 30755125 [3, 5, 1447] .L))))
    (window48 (.W 15377563 [3] (.both 15377563 (.W 30755125 [3, 5, 7, 1447] .L)))))) (window36 (.B
    4811647 (window48 (.W 15377563 [37] (.both 15377563 (.W 30755125 [3, 5, 71, 1447] .L))))
    (window48 (.W 15377563 [3] (.both 15377563 .L))))))) (.W 4194271 [7, 41] (.B 4194271 (window36
    (.B 4811647 (.W 6291437 [5, 29] (.B 6291437 (.W 12582873 [3, 7, 37, 47] (.W 25165745 [3, 5, 79,
    1447] .L)) (.W 12582873 [3, 5, 7, 31, 37, 47, 131] (.W 15377567 [5, 11] (.B 15377567 (.W
    30755133 [3, 5, 1447] .L) (.W 28869881 [3, 5, 11, 13, 19, 31, 79, 1447] (.both 28869881
    .L))))))) (.W 6291437 [5, 29] (.B 6291437 (.W 12582873 [3, 7, 47] (.W 25165745 [3, 5, 7, 79,
    1447] .L)) (.W 12582873 [3, 5, 7, 31, 47, 107, 131] (.W 14434943 [5, 11] (.both 14434943
    .L))))))) (window36 (.B 4811647 (.W 6291437 [5, 29, 1873] (.B 6291437 (.W 12582873 [3, 37, 47]
    (.W 25165745 [3, 5, 71, 79, 1447] .L)) (.W 12582873 [3, 5, 7, 31, 37, 47, 131] (.W 15377567 [5,
    11] (.both 15377567 .L))))) (.W 6291437 [5, 29, 1873] (.B 6291437 (.W 12582873 [3, 47] .L) (.W
    12582873 [3, 5, 7, 31, 47, 107, 131] .L)))))))))))) (window11 (.B 1281463 (.W 2562925 [3, 7, 59,
    71, 241] (.W 3145721 [5, 11, 113] (.B 3145721 (.W 4194271 [7, 41] (.B 4194271 (window36 (.B
    4811647 (window48 (.W 19246585 [3, 5, 7, 19, 37, 1447] .L)) (window48 (.W 19246585 [3, 5, 7, 19,
    1447] .L)))) (window36 (.B 4811647 (.W 9623293 [3, 47] (.W 19246585 [3, 5, 7, 19, 37, 71, 1447]
    .L)) (.W 9623293 [3, 47] (.W 19246585 [3, 5, 7, 19, 71, 1447] .L)))))) (.W 4194271 [5, 7, 13,
    41] (.B 4194271 (window37 (.B 4811647 (.W 9623293 [3, 5, 7, 17, 23, 29, 47] (.W 16777183 [3, 5,
    7, 11, 31, 37, 47, 1447] (.both 16777183 .L))) (.W 9623293 [3, 5, 7, 17, 23, 29, 47, 107] (.W
    14434943 [3, 7, 11, 31, 47] (.both 14434943 .L))))) (window37 (.B 4811647 (.W 9623293 [3, 5, 17,
    23, 29, 47, 1873] (.W 16777183 [5, 7, 11, 31, 37, 47, 71, 1447] (.both 16777183 .L))) (.W
    9623293 [3, 5, 17, 23, 29, 47, 107, 1873] (.W 14434943 [3, 5, 7, 11, 31, 47] (.both 14434943
    .L)))))))))) (window24 (.W 3145721 [3, 5, 11, 113] (.B 3145721 (.W 4194271 [7, 41] (.B 4194271
    (window36 (.both 4811647 (.W 9623293 [3, 5, 7, 47] .L))) (window36 (.both 4811647 (.W 9623293
    [3, 5, 47] .L))))) (.W 3844391 [5, 13] (.B 3844391 (.W 4194271 [7, 41] (.B 4194271 (window37
    (.both 4811647 (window48 .L))) (window37 (.both 4811647 (.W 9623293 [3, 47] .L))))) (.W 4194271
    [7, 41] (.B 4194271 (window37 (.B 4811647 (.W 9623293 [3, 5, 7, 23, 29, 47, 131] .L) (.W 9623293
    [3, 5, 7, 23, 29, 47, 107, 131] .L))) (window37 (.B 4811647 (.W 9623293 [3, 5, 23, 29, 47, 131,
    1873] .L) (.W 9623293 [3, 5, 23, 29, 47, 107, 131, 1873] .L)))))))))))))) (window6 (window11 (.B
    1281463 (.W 2562925 [3, 7, 59, 71, 241] (.W 4194271 [5, 7, 11, 13, 41, 113] (.B 4194271
    (window36 (.B 4811647 (.W 9623293 [3, 5, 7, 17, 29, 47] .L) .L)) (window36 (.both 4811647
    .L))))) (window24 (.W 3844391 [3, 5, 11, 13, 113] (.both 3844391 .L)))))))) (window4 (.B 524287
    (.W 1048573 [3, 5, 13] (.B 1048573 (window11 (.B 1281463 (window21 (.W 4194271 [3, 5, 7, 11, 13,
    113] (.B 4194271 (window36 (.B 4811647 (.W 6291437 [3, 5, 17] certificate54) (.W 6291437 [3, 5,
    17] certificate55))) (window36 (.B 4811647 (.W 6291437 [3, 5, 17, 1873] certificate54) (.W
    6291437 [3, 5, 17, 1873] certificate55)))))) (window21 (.W 3844391 [3, 5, 7, 11, 13, 113] (.B
    3844391 (.W 4194271 [3, 7] (.both 4194271 certificate39)) (.W 4194271 [3, 7] (.B 4194271
    (window36 (.both 4811647 certificate83)) (window36 (.both 4811647 (.W 6291437 [5, 17, 1873]
    (.both 6291437 .L))))))))))) (window11 (.B 1281463 (window21 (.W 3145721 [5, 7, 11, 113] (.B
    3145721 (.W 4194271 [3, 7] (.B 4194271 certificate39 (window36 (.both 4811647 (.W 9623293 [3,
    47, 137] .L))))) (.W 4194271 [3, 5, 7, 13] (.B 4194271 (window37 (.B 4811647 (.W 9623293 [3, 5,
    7, 17, 23, 47, 137] .L) (.W 9623293 [3, 5, 7, 17, 23, 47, 107, 137] .L))) (window37 (.B 4811647
    (.W 9623293 [3, 5, 17, 23, 47, 137, 1873] .L) (.W 9623293 [3, 5, 17, 23, 47, 107, 137, 1873]
    .L)))))))) (window21 (.W 3145721 [3, 7, 11, 113] (.B 3145721 (.W 4194271 [3, 7] (.B 4194271
    (window36 (.both 4811647 .L)) .L)) (.W 3844391 [5, 13] (.B 3844391 (.W 4194271 [3, 7]
    certificate89) (.W 4194271 [3, 7] (.B 4194271 (window37 (.both 4811647 .L)) .L))))))))))) (.W
    1048573 [3, 5, 13] (window11 (.B 1281463 (window21 (.W 4194271 [3, 5, 7, 11, 13, 113]
    certificate89)) (window21 .L)))))))) (.W 524221 [3, 5, 7, 11] (window4 (.B 524287 (.W 1048447
    [3, 5] (.B 1048447 (window8 (.B 1048573 (window11 (.B 1281463 (.W 2096893 [3, 7, 59, 71, 241]
    (.both 2096893 (.W 4193785 [3, 5, 7, 11, 13, 113] .L))) (.W 2096893 [3, 5, 7, 59, 71, 241]
    (.both 2096893 (.W 3844391 [3, 5, 7, 11, 13, 113] (.both 3844391 .L)))))) (window11 (.B 1281463
    (.W 2096893 [3, 7, 59, 71, 241] (.both 2096893 (.W 3145721 [3, 5, 7, 11, 113] (.both 3145721
    .L)))) (.W 2096893 [3, 5, 7, 59, 71, 241] (.both 2096893 (.W 3145721 [3, 7, 11, 113] (.both
    3145721 .L)))))))) (window8 (.B 1048573 (window11 (.B 1281463 (.W 2562925 [3, 5, 7, 23, 59, 71,
    241] (.W 4194271 [5, 7, 11, 13, 61, 113] certificate89)) (.W 2562925 [3, 5, 7, 23, 59, 71, 241]
    .L))) (window11 certificate56))))) (.W 1048447 [3, 5] (.B 1048447 (.W 1281463 [3, 13, 211] (.B
    1281463 (.W 2096893 [3, 7, 59, 71, 241] (.both 2096893 .L)) (.W 2096893 [3, 5, 7, 59, 71, 241]
    (.both 2096893 .L)))) (.W 1281463 [3, 13, 211] certificate56)))))))) (.W 262111 [23] (.B 262111
    (.W 524221 [3, 7, 11] (.B 524221 (window4 (.B 524287 (window6 (.B 1048573 (.W 2097145 [3, 7, 59,
    71, 211, 241] (.W 2562943 [3, 5, 7] (.both 2562943 .L))) (.W 2097145 [3, 7, 59, 71, 211, 241]
    .L))) (window6 (.W 2097145 [3, 7, 59, 71, 211, 241] .L)))) (window4 (.B 524287 (.W 1048573 [3,
    5, 13] (.both 1048573 (.W 2097145 [3, 5, 7, 13, 59, 71, 211, 241] .L))) (.W 1048573 [3, 5, 13]
    (.W 2097145 [3, 5, 7, 13, 59, 71, 211, 241] .L)))))) (.W 524221 [3, 7, 11] (window4 (.B 524287
    (.W 1048447 [3, 5] (.B 1048447 (window8 (.both 1048573 (.W 2096893 [3, 7, 59, 71, 211, 241]
    (.both 2096893 .L)))) (window8 (.both 1048573 (.W 2097145 [3, 7, 23, 59, 71, 211, 241] .L)))))
    certificate85))))))) (.W 160183 [3] (.B 160183 (.W 262111 [23] (.B 262111 (.W 524221 [3, 5, 7]
    (.B 524221 (window3 (.B 524287 (.W 1048573 [3, 5, 17] (.B 1048573 (window11 (.both 1281463
    (window24 .L))) (window11 (.B 1281463 (.W 2562925 [3, 7, 59, 71, 241] .L) (window24 .L))))) (.W
    1048573 [3, 5, 17] (window11 (.both 1281463 .L))))) (window3 (.B 524287 (window5 (.both 1048573
    certificate40)) (window5 .L))))) (.W 524221 [3, 5, 7] (window4 (.B 524287 (.W 1048447 [3, 5] (.B
    1048447 (.W 1048573 [] (.both 1048573 (window11 (.both 1281463 .L)))) .L)) certificate85)))))
    (.W 262111 [23] (.B 262111 (.W 524221 [3, 7] (.B 524221 (window3 (.both 524287 (.W 1048573 [3,
    5, 17] .L))) (window3 (.both 524287 (window5 .L))))) (.W 524221 [3, 7] (window4 (.both 524287
    certificate85)))))))))
    [37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [75181, 36037, 16381, 15583, 9397, 73, 5] 75181 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk40 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 75181) : False := by
  by_cases hp : 75181 ∈ P
  · exact frontierChunk38 C (incl hs hp (by decide))
  · exact frontierChunk39 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk41 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [37591, 20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 37591) : False := by
  exact frontierChunk40 C (extend (F := [3, 5, 7]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk42 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [37591, 36037, 16381, 15583, 9397, 73, 5] 37591) : False := by
  exact sound C
    (.W 75181 [3, 5, 7] (window1 (.B 131071 (.W 160183 [3, 7] (.B 160183 (.W 262111 [3, 5, 23] (.B
    262111 (.W 524221 [3, 5, 11, 47] (.both 524221 (window4 (.both 524287 (.W 1048573 [3, 5, 13, 17,
    29] .L))))) (.W 524221 [3, 5, 11, 47] .L))) (.W 262111 [3, 5, 23] (.both 262111 (.W 524221 [3,
    11, 47] .L))))) (.W 160183 [3, 7] (.B 160183 (.W 262111 [3, 5, 23] (.both 262111 (.W 524221 [3,
    5, 11, 47] .L))) (.W 262111 [3, 5, 23] (.both 262111 (.W 524221 [3, 11, 47] .L))))))))
    [20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [37591, 36037, 16381, 15583, 9397, 73, 5] 37591 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk43 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 37591) : False := by
  by_cases hp : 37591 ∈ P
  · exact frontierChunk41 C (incl hs hp (by decide))
  · exact frontierChunk42 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk44 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [36037, 16381, 15583, 9397, 73, 5] 36037) : False := by
  exact frontierChunk43 C (extend (F := []) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk45 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [16381, 15583, 9397, 73, 5] 36037) : False := by
  by_cases hp : 36037 ∈ P
  · exact frontierChunk8 C (incl hs hp (by decide))
  · exact frontierChunk44 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk46 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [20023, 8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [16381, 15583, 9397, 73, 5] 20023) : False := by
  exact frontierChunk45 C (extend (F := [3, 7]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk47 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [20023, 16381, 15583, 9397, 73, 5] 20023) : False := by
  exact sound C
    (.W 36037 [3, 7] (.B 36037 (.W 72073 [3, 7] (.B 72073 (.W 131071 [3, 5] (.B 131071 (.W 262111 [3, 5]
    (.both 262111 (.W 524221 [3, 7, 11] .L))) (.W 262111 [3, 5] (.both 262111 .L)))) (.W 131071 [3,
    5] (.both 131071 (.W 262111 [3, 5] (.both 262111 .L)))))) (.W 37591 [] (.B 37591 (.W 75181 [3,
    5, 7] (.B 75181 (.W 131071 [3, 5] (.B 131071 (.W 262111 [3, 23, 53] (.both 262111 (.W 524221 [3,
    7, 11] .L))) (.W 262111 [3, 23, 53] (.both 262111 .L)))) (.W 131071 [3, 5] (.both 131071 (.W
    262111 [3, 23] (.both 262111 .L)))))) (.W 75181 [3, 5, 7] (window1 (.B 131071 (.W 185221 [3, 7]
    (.B 185221 .L (.W 262111 [3, 5, 23] (.both 262111 .L)))) (.W 185221 [3, 7] (.both 185221
    .L)))))))))
    [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [20023, 16381, 15583, 9397, 73, 5] 20023 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [16381, 15583, 9397, 73, 5] 20023) : False := by
  by_cases hp : 20023 ∈ P
  · exact frontierChunk46 C (incl hs hp (by decide))
  · exact frontierChunk47 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [16381, 15583, 9397, 73, 5] 16381) : False := by
  exact frontierChunk48 C (extend (F := [3, 19]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [15583, 9397, 73, 5] 16381) : False := by
  by_cases hp : 16381 ∈ P
  · exact frontierChunk4 C (incl hs hp (by decide))
  · exact frontierChunk49 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [15583, 9397, 73, 5] 15583) : False := by
  exact frontierChunk50 C (extend (F := [5]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [9397, 73, 5] 15583) : False := by
  by_cases hp : 15583 ∈ P
  · exact frontierChunk3 C (incl hs hp (by decide))
  · exact frontierChunk51 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [9397, 73, 5] 9397) : False := by
  exact frontierChunk52 C (extend (F := [3]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 9397) : False := by
  by_cases hp : 9397 ∈ P
  · exact frontierChunk2 C (incl hs hp (by decide))
  · exact frontierChunk53 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [8191, 2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 8191) : False := by
  exact frontierChunk54 C (extend (F := []) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [8191, 73, 5] 8191) : False := by
  exact sound C
    (.W 9397 [] (.B 9397 (.W 15583 [3] (.B 15583 (.W 18793 [3] (.B 18793 .U (.W 20023 [] (.B 20023 (.W
    40045 [3, 5, 7] (.W 80089 [3, 5] (.W 131071 [3, 7] (.B 131071 .U (.W 160183 [3] (.B 160183 .U
    (.W 320365 [3, 13] (.W 524287 [3, 5] (.B 524287 (window5 (.B 1048573 .U (.W 1994623 [3, 5, 7,
    11, 71, 521] (.B 1994623 .U (.W 2562943 [3, 7] (.B 2562943 .U (.W 3145721 [5] (.B 3145721 .U (.W
    4811263 [3, 5, 13, 23] (.B 4811263 .U (.W 9622525 [3, 5, 23, 47, 1609] (.W 11967743 [3, 5] (.B
    11967743 (.W 16777183 [] (.B 16777183 .U (.W 33554365 [3, 5] (window68 (.B 41007103 (.W 82014205
    [3, 5, 31, 709] (.W 164028409 [3, 5, 7] (.W 328056817 [3, 5, 7] (.W 656113633 [3, 233, 307]
    .L)))) (.W 82014205 [3, 5, 31, 709] (.W 164028409 [3, 7] (.W 328056817 [3, 5, 7] .L)))))))) (.W
    14433791 [11, 47] (.B 14433791 (.W 16777183 [3] (.B 16777183 (.W 33554365 [3, 229597] (.W
    41007103 [5, 31] (.B 41007103 .U (.W 57735163 [] (.B 57735163 .U (.W 115470325 [3] (.W 230940649
    [3, 5, 7, 19] (.W 461881297 [3, 5] (.W 923762593 [3, 5, 7, 19, 23, 233] (.W 1847525185 [3, 7]
    (window105 (.B 2147483647 (.W 2496147271 [] (.both 2496147271 (.W 4992294541 [3, 5, 9241] .L)))
    (.W 2496147271 [] (.both 2496147271 (.W 4992294541 [3, 5] .L))))))))))))))) (.W 33554365 [3,
    229597] (window68 (.B 41007103 (.W 57735163 [] (.B 57735163 (.W 115470325 [3, 5] (.W 230940649
    [3, 5, 7] (.W 461881297 [3, 7, 307] (.W 923762593 [3, 7, 13, 233] .L)))) (.W 115470325 [3, 5]
    (.W 230940649 [3, 5, 7] (.W 461881297 [3, 5, 7, 307] .L))))) (.W 57735163 [] (.B 57735163 (.W
    115470325 [3, 5] (.W 230940649 [3, 5, 7] (.W 461881297 [3, 7] .L))) (.W 115470325 [3, 5] (.W
    230940649 [3, 5, 7] .L))))))))) (.W 16777183 [3, 7] (.B 16777183 (.W 23935487 [3, 5] (.B
    23935487 (window67 (.B 41007103 (.W 82014205 [3, 31] (.W 164028409 [3, 5, 7, 19] (.W 328056817
    [3, 5] (.W 382967791 [307] (.B 382967791 (.W 765935581 [3, 5, 233] (.W 1531871161 [3, 5, 13, 19]
    (window107 (.both 2147483647 (.W 4294967293 [3, 53] .L))))) (.W 765935581 [3, 5, 233] (.W
    1531871161 [3, 5, 13] (.W 2147483647 [17, 1801] certificate86)))))))) (.W 82014205 [3, 31] (.W
    164028409 [3, 7, 19] (.W 328056817 [3, 5] (.W 382967791 [3, 13] (.B 382967791 (.W 765935581 [3,
    5, 23, 233] .L) .L))))))) (.W 30755327 [19, 3391] (.B 30755327 (.W 61510653 [3, 5, 31, 229597]
    (.W 123021305 [3, 31] (.W 123021307 [] (.B 123021307 (.W 246042613 [3, 5, 7, 19] (.W 492085225
    [3, 5, 239, 313] .L)) (.W 246042613 [3, 5, 7, 19] (.W 492085225 [3, 5, 313] .L)))))) (.W
    41007103 [3, 5, 31, 229597] (.B 41007103 (.W 82014205 [3, 5, 7, 31, 7669] (.W 100663097 [5, 43]
    (.B 100663097 (.W 201326193 [3, 5, 7] (.W 402652385 [3, 5, 307, 313] .L)) (.W 201326193 [3, 5,
    7, 13, 19] (.W 246042617 [5, 13, 1223] (.B 246042617 (.W 492085233 [3, 5, 313] .L) (.W 382967807
    [3, 5, 307, 313] (.both 382967807 .L)))))))) (.W 82014205 [3, 5, 7, 31, 7669] (.W 100663097 [3,
    43] (.B 100663097 (.W 201326193 [3, 5, 7] .L) (.W 201326193 [3, 5, 7, 13, 19] .L)))))))))) (.W
    23935487 [3, 5] (.B 23935487 (window68 (.B 41007103 (.W 82014205 [3, 5, 31] (.W 164028409 [3, 5,
    7] (.W 328056817 [3, 5, 7] .L))) (.W 82014205 [3, 5, 31] (.W 164028409 [3, 7] .L)))) (.W
    30755327 [5, 19, 3391] (.B 30755327 (.W 61510653 [3, 31, 229597] (.W 123021305 [3, 5, 31] .L))
    (.W 41007103 [3, 31, 229597] (.both 41007103 (.W 82014205 [3, 5, 7, 19, 31, 7669] (.W 164028409
    [3, 5, 7, 17, 43] .L))))))))))))))))))))))))) (window5 (.W 1994623 [3, 5, 7, 11, 71, 521] (.B
    1994623 (.W 2562943 [3, 7] (.B 2562943 (.W 4811263 [3, 5, 13, 23] (.B 4811263 (.W 9622525 [3, 5,
    47] (.W 15377657 [3, 5, 11, 59] (.both 15377657 .L))) (.W 9622525 [3, 5, 47] (.W 14433791 [3,
    11, 59] (.both 14433791 .L))))) (.W 4811263 [3, 5, 13, 23] (.both 4811263 (.W 9622525 [3, 5, 23,
    47] .L))))) (.W 2562943 [3, 7] (.B 2562943 (.W 4811263 [3, 5, 13, 23] (.both 4811263 (.W 9622525
    [5, 47, 1609] .L))) (.W 4811263 [3, 5, 13, 23] (.both 4811263 (.W 9622525 [3, 5, 23, 47, 1609]
    .L))))))))))))))))) (.W 40045 [3, 5, 7] (.W 80089 [3, 5] (.W 131071 [5, 7] (.B 131071 (.W 262141
    [3] (.W 524281 [3, 5, 7, 11, 13] .L)) (.W 262141 [3] .L))))))))) (.W 18793 [3] (.B 18793 (.W
    20023 [] (.B 20023 (.W 40045 [3, 5, 7] (.W 80089 [3, 5] (.W 131071 [3] (.B 131071 (.W 150343 []
    (.B 150343 .U (.W 160183 [] (.B 160183 .U (.W 320365 [3, 11, 23] (window4 (.B 524287 (.W 1048573
    [5, 13] (.B 1048573 (.W 2097145 [3, 7, 13, 59, 71] (.W 2562943 [5, 7, 97] (.B 2562943 (window32
    (.B 4194271 (.W 6291437 [3, 5] (.B 6291437 (.W 12582873 [3, 5, 7, 47] .L) (.W 12582873 [3, 5, 7,
    31, 47, 71] .L))) (.W 6291437 [3, 5, 1873] (.B 6291437 (.W 12582873 [3, 5, 47] .L) (.W 12582873
    [3, 5, 7, 31, 47, 71] .L))))) (window32 (.B 4194271 (.W 6291437 [3, 5] (.B 6291437 (.W 12582873
    [3, 5, 7, 47] .L) (.W 12582873 [3, 5, 7, 23, 31, 47, 71] .L))) (.W 6291437 [3, 5, 1873] (.B
    6291437 .L (.W 12582873 [3, 5, 7, 23, 31, 47, 71] .L)))))))) (.W 2097145 [3, 7, 13, 59, 71] (.W
    2562943 [3, 7, 97] (.B 2562943 (.W 3145721 [11, 113] (.B 3145721 (.W 4194271 [7] (.both 4194271
    (window39 .L))) certificate41)) (.W 3145721 [11, 113] (.B 3145721 (.W 4194271 [7] certificate46)
    certificate41))))))) (.W 1048573 [5, 13] (.W 2097145 [3, 7, 13, 59, 71] (.W 2562943 [7, 97]
    (.both 2562943 (window32 certificate89)))))))))))) (.W 150343 [] (.B 150343 (.W 160183 [] (.B
    160183 (.W 320365 [3, 5, 23] (.W 524287 [3, 5] (.B 524287 .U (window5 (.W 1202743 [3] (.B
    1202743 .U (window10 (.B 1281463 .U (.W 2562925 [3, 5, 7, 59, 71] (.W 3844391 [3, 11, 13, 113]
    (.B 3844391 .U (.W 7688781 [3, 5, 7, 269] (.W 14432927 [3, 11, 31, 47, 131] (.B 14432927 (.W
    28865853 [3, 5, 79] (.W 57731705 [3, 31] (.W 115463409 [3, 5, 11, 83] (.W 156018241 [3, 7] (.B
    156018241 (.W 312036481 [3, 23] .L) (.W 312036481 [3, 5, 23] .L)))))) (.W 15377567 [] (.B
    15377567 (.W 30755133 [3, 5, 7] (.W 61510265 [3, 31] (.W 123020529 [3, 5, 7, 83] (.W 246041057
    [3, 7, 5779] .L)))) (.W 30755133 [3, 5, 7, 11, 19, 79] (.W 61510265 [3, 5, 13, 17, 31, 7669] (.W
    61510271 [] (.B 61510271 (.W 123020541 [3, 5, 83] .L) (.W 123020541 [3, 5, 61, 83]
    .L))))))))))))))))))))) (.W 320365 [3, 5, 23] (window4 (.B 524287 (window5 (.B 1048573 (.W
    1202743 [3] (.B 1202743 (.W 2405485 [3, 5, 7, 59, 71] (.W 2562943 [5] (.B 2562943 (.W 5125885
    [3, 7, 13, 113] (.W 6291437 [5] (.both 6291437 .L))) (.W 5125885 [3, 5, 7, 13, 113] (.W 6291437
    [3, 5] (.both 6291437 .L)))))) (.W 2405485 [3, 5, 7, 59, 71] (.W 2562943 [3] (.both 2562943 (.W
    5125885 [3, 5, 7, 11, 13, 113] .L)))))) (.W 1202743 [3] (.B 1202743 (.W 2405485 [3, 7, 59, 71]
    (.W 2562943 [5] (.B 2562943 (.W 3145721 [113] (.B 3145721 (.W 6291441 [3, 5, 7] .L) (.W 6291441
    [3, 5, 7, 13] .L))) (.W 3145721 [113] (.B 3145721 (.W 6291441 [3, 7] .L) (.W 6291441 [3, 5, 7,
    13] .L)))))) (.W 2405485 [3, 5, 7, 59, 71] (.W 2562943 [3] (.B 2562943 (.W 3145721 [113] (.B
    3145721 (.W 6291441 [3, 5, 7] .L) (.W 6291441 [3, 5, 7, 11, 13] .L))) (.W 3145721 [113] (.B
    3145721 .L (.W 6291441 [3, 5, 7, 11, 13] .L)))))))))) (window5 (.W 1202743 [3] (.B 1202743 (.W
    2405485 [3, 7, 59, 71] .L) (.W 2405485 [3, 5, 7, 59, 71] .L))))))))) (.W 160183 [] (.B 160183
    (.W 320365 [3, 23] (.W 524287 [3, 5] (.B 524287 (window5 (.B 1048573 (.W 1281463 [3] (.B 1281463
    (window20 (.W 5125849 [3, 5, 7, 13, 113] .L)) (window20 (.W 3844391 [3, 5, 13, 113] (.both
    3844391 .L))))) (.W 1281463 [3] (.B 1281463 (.W 2562925 [3, 7, 13, 59, 71, 97] (window28 (.B
    3145721 (.W 6291441 [3, 7] .L) (.W 6291441 [3, 5, 7, 13] .L)))) (window20 (.W 3145721 [3, 113]
    (.both 3145721 .L))))))) (window5 (.W 1281463 [3] (.B 1281463 (.W 2562925 [3, 7, 13, 59, 71, 97]
    .L) (window20 .L))))))) (.W 320365 [3, 23] (window4 (.B 524287 (.W 1048573 [5] (.both 1048573
    (.W 2097145 [3, 7, 13, 59, 71] .L))) (.W 1048573 [5] .L)))))))))))) (.W 40045 [3, 5, 7] (.W
    80089 [3, 5] (.W 131071 [3, 5] (.B 131071 (.W 150343 [] (.both 150343 (.W 300685 [3, 11, 23]
    .L))) (.W 150343 [] (.both 150343 (.W 300685 [3, 23] .L))))))))) (.W 20023 [] (.B 20023 (.W
    40045 [3, 7] (.W 80089 [3, 5] (.W 131071 [3] (.B 131071 (.W 160183 [3] (.both 160183 (.W 320365
    [3, 11, 13, 23] .L))) (.W 160183 [3] (.both 160183 (.W 320365 [3, 13, 23] .L))))))) (.W 40045
    [3, 7] (.W 80089 [3, 5] (.W 131071 [3, 5] (.both 131071 .L)))))))))) (.W 15583 [3] (.B 15583 (.W
    20023 [3, 5, 19] (.B 20023 (.W 37591 [3, 5, 7] (.B 37591 (.W 75181 [3, 5] (.B 75181 (.W 131071
    [3, 7] (.B 131071 (.W 160183 [53] (.both 160183 (.W 320365 [3, 11] .L))) (.W 160183 [53] (.both
    160183 (.W 320365 [3] .L))))) (.W 131071 [3, 7] (.B 131071 (.W 160183 [3] (.both 160183 (.W
    320365 [3, 7, 11] .L))) (.W 160183 [3] (.both 160183 .L)))))) (.W 75181 [3, 5, 7] (window1 (.B
    131071 (.W 160183 [3, 7] (.B 160183 (.W 320365 [3, 5, 11, 47] .L) .L)) .L))))) (.W 37591 [3, 5,
    7] (.B 37591 (.W 75181 [3] (.both 75181 (.W 131071 [5, 7] (.both 131071 .L)))) (.W 75181 [3, 7]
    (window1 (.both 131071 .L))))))) (.W 20023 [3, 5, 19] (.B 20023 (.W 36037 [3, 7] (.B 36037 (.W
    72073 [3, 5, 7] (.both 72073 (.W 131071 [3] (.both 131071 .L)))) (.W 37591 [] (.B 37591 (.W
    75181 [3, 5] (.both 75181 (.W 131071 [3] (.both 131071 .L)))) (.W 75181 [3, 5, 7] (window1
    (.both 131071 .L))))))) (.W 36037 [3, 7] (.B 36037 (.W 72073 [3, 7] .L) (.W 37591 [] (.B 37591
    (.W 75181 [3, 5] .L) (.W 75181 [3, 5, 7] .L)))))))))))
    [2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [8191, 73, 5] 8191 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 8191) : False := by
  by_cases hp : 8191 ∈ P
  · exact frontierChunk55 C (incl hs hp (by decide))
  · exact frontierChunk56 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 5005) : False := by
  exact frontierChunk57 C (extend (F := [3, 5]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [2503, 487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 2503) : False := by
  exact frontierChunk58 C (extend (F := [3, 5, 17]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [2503, 73, 5] 2503) : False := by
  exact sound C
    (.W 5005 [3, 5, 17] (.W 8191 [3] (.B 8191 (.W 9397 [] (.B 9397 (.W 15583 [5] (.B 15583 (.W 16381 []
    (.B 16381 (.W 18793 [3] (.B 18793 (.W 37585 [3, 5, 7, 181] (.W 40063 [5] (.both 40063 (.W 80125
    [3] .L)))) (.W 37585 [3, 5, 7, 181] (.W 40063 [3] (.both 40063 (.W 80125 [3, 5] .L)))))) (.W
    18793 [3] (.B 18793 (.W 37585 [3, 5, 7] (.W 40063 [5] (.both 40063 (.W 80125 [3, 7] .L)))) (.W
    37585 [3, 5, 7] (.W 40063 [3] (.both 40063 (.W 80125 [3, 5, 7] .L)))))))) (.W 16381 [] (.B 16381
    (.W 18793 [3] (.B 18793 (.W 37585 [3, 7, 181] (.W 40063 [5] (.both 40063 (.W 80125 [3, 5] .L))))
    (.W 37585 [3, 7, 181] (.W 40063 [3] (.both 40063 (.W 80125 [3, 5] .L)))))) (.W 18793 [3] (.B
    18793 (.W 37585 [3, 7] (.W 40063 [5] (.both 40063 (.W 80125 [3, 5, 7] .L)))) (.W 37585 [3, 7]
    .L))))))) (.W 15583 [3, 5] (.B 15583 (.W 16381 [5] (.B 16381 (.W 32761 [3, 5, 19] (.W 37591 [7,
    181] (.B 37591 (.W 40063 [] (.both 40063 (.W 75181 [3] (.both 75181 .L)))) (.W 40063 [3] (.B
    40063 (.W 80125 [3, 5, 7] .L) (.W 80125 [3, 5, 7, 107] .L)))))) (.W 32761 [3, 5, 19] (.W 37591
    [3, 7] (.both 37591 .L))))) (.W 16381 [5] (.B 16381 (.W 32761 [3, 19] (.W 36037 [7, 181] (.B
    36037 .L (.W 37591 [] (.both 37591 .L))))) (.W 32761 [3, 19] .L))))))) (.W 9397 [] (.B 9397 (.W
    15583 [5] (.B 15583 (.W 18793 [3] (.both 18793 (.W 37585 [3, 5, 7] .L))) (.W 18793 [3] (.both
    18793 (.W 37585 [3, 7] .L))))) (.W 15583 [3, 5] (.both 15583 (.W 31165 [3, 5, 19] .L))))))))
    [487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [2503, 73, 5] 2503 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 2503) : False := by
  by_cases hp : 2503 ∈ P
  · exact frontierChunk59 C (incl hs hp (by decide))
  · exact frontierChunk60 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 1945) : False := by
  exact frontierChunk61 C (extend (F := [3, 23]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 973) : False := by
  exact frontierChunk62 C (extend (F := [3, 5, 7]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [487, 313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 487) : False := by
  exact frontierChunk63 C (extend (F := [3, 5, 7]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [487, 73, 5] 487) : False := by
  exact sound C
    (.W 973 [3, 5, 7] (.W 1945 [3, 5, 7] (.W 1951 [] (.B 1951 (.W 2503 [3, 23] (.B 2503 (.W 5005 [3, 5,
    17, 83] (.W 8191 [3, 5] (.B 8191 (.W 9397 [] (.B 9397 .L (.W 15607 [3] (.both 15607 .L)))) .L)))
    (.W 5005 [3, 5, 17, 83] (.W 8191 [3] (.both 8191 .L))))) (.W 2503 [3, 23] (.B 2503 (.W 4513 [3,
    17] (.B 4513 (.W 8191 [3, 5] (.both 8191 .L)) (.W 8191 [3, 5, 37] (.both 8191 .L)))) (.W 4513
    [3, 17] (.B 4513 (.W 8191 [3] (.both 8191 .L)) (.W 8191 [3, 5, 37] (.both 8191 .L))))))))))
    [313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [487, 73, 5] 487 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 487) : False := by
  by_cases hp : 487 ∈ P
  · exact frontierChunk64 C (incl hs hp (by decide))
  · exact frontierChunk65 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [313, 157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 313) : False := by
  exact frontierChunk66 C (extend (F := []) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [313, 73, 5] 313) : False := by
  exact sound C
    (.W 487 [] (.B 487 (.W 973 [3, 7] (.W 1945 [3, 5, 7] (.W 3889 [3, 23] .L))) (.W 973 [3, 7] (.W 1945
    [3, 5, 7] (.W 1951 [] (.both 1951 (.W 3901 [3, 23] .L)))))))
    [157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [313, 73, 5] 313 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 313) : False := by
  by_cases hp : 313 ∈ P
  · exact frontierChunk67 C (incl hs hp (by decide))
  · exact frontierChunk68 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [157, 127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 157) : False := by
  exact frontierChunk69 C (extend (F := [3, 5, 11]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [127, 61, 37, 31, 3, 7, 13, 19, 79] [157, 73, 5] 157) : False := by
  exact sound C
    (.W 313 [3, 5, 11] (.W 487 [3] (.B 487 (.W 631 [3, 7] (.B 631 (.W 1261 [3, 5, 7] (.W 2521 [3, 13,
    23] .L)) (.W 1261 [3, 5, 7] (.W 2521 [3, 23] .L)))) (.W 631 [3, 7] (.B 631 (.W 1261 [3, 5, 7]
    (.W 1951 [13] (.both 1951 .L))) (.W 1261 [3, 5, 7] .L))))))
    [127, 61, 37, 31, 3, 7, 13, 19, 79] [157, 73, 5] 157 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk72 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 157) : False := by
  by_cases hp : 157 ∈ P
  · exact frontierChunk70 C (incl hs hp (by decide))
  · exact frontierChunk71 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk73 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [127, 61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 127) : False := by
  exact frontierChunk72 C (extend (F := [3]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk74 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [61, 37, 31, 3, 7, 13, 19, 79] [127, 73, 5] 127) : False := by
  exact sound C
    (.W 157 [3] (.B 157 (.W 313 [3, 5] (.B 313 (.W 487 [] (.both 487 (.W 973 [3, 5, 7] (.W 1945 [3, 7]
    .L)))) (.W 487 [] (.B 487 (.W 973 [3, 7] (.W 1945 [3, 5, 7] .L)) (.W 973 [3, 7] .L))))) (.W 313
    [3, 5] (.W 487 [3] (.B 487 (.W 631 [3, 7] (.both 631 (.W 1261 [3, 7] .L))) (.W 631 [3, 7] (.B
    631 (.W 1261 [3, 7] .L) .L)))))))
    [61, 37, 31, 3, 7, 13, 19, 79] [127, 73, 5] 127 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk75 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 127) : False := by
  by_cases hp : 127 ∈ P
  · exact frontierChunk73 C (incl hs hp (by decide))
  · exact frontierChunk74 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk76 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [61, 37, 31, 3, 7, 13, 19, 79] [73, 5] 73) : False := by
  exact frontierChunk75 C (extend (F := [11]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk77 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [61, 37, 31, 3, 7, 13, 19, 79] [5] 73) : False := by
  by_cases hp : 73 ∈ P
  · exact frontierChunk1 C (incl hs hp (by decide))
  · exact frontierChunk76 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk78 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [61, 37, 31, 3, 7, 13, 19, 79] [5] 61) : False := by
  exact frontierChunk77 C (extend (F := [3]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk79 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [37, 31, 3, 7, 13, 19, 79] [61, 5] 61) : False := by
  exact sound C
    (.W 73 [3] (.B 73 (.W 127 [3] (.B 127 (.W 157 [5] (.B 157 (.W 313 [3, 11, 13] (.B 313 (.W 625 [3, 7,
    11] (.W 991 [5] (.B 991 (.W 1981 [3, 5] (.W 2503 [3, 5, 7, 23] (.both 2503 (.W 5005 [3, 17]
    .L)))) (.W 1981 [3, 5] (.W 2503 [3, 5, 23] (.both 2503 (.W 3967 [] (.both 3967 .L)))))))) (.W
    625 [3, 7, 11] (.W 991 [3] (.both 991 (.W 1981 [3, 5] .L)))))) (.W 313 [3, 11, 13] (.W 625 [3,
    7, 11] (.W 631 [] (.B 631 (.W 991 [] (.both 991 (.W 1981 [3, 5, 13] .L))) (.W 991 [] (.B 991 (.W
    1981 [3, 5] .L) .L)))))))) (.W 157 [5] (.B 157 (.W 313 [3, 13] (.B 313 (.W 625 [3, 7, 11] (.W
    991 [5] (.both 991 .L))) (.W 625 [3, 7, 11] (.W 991 [3] (.both 991 .L))))) (.W 313 [3, 13] (.W
    625 [3, 7, 11] .L)))))) (.W 127 [3] (.B 127 (.W 157 [3] (.B 157 (.W 313 [3, 5, 11, 13] (.B 313
    (.W 625 [3, 7] (.W 991 [5] (.both 991 .L))) (.W 625 [3, 7] (.W 991 [3] (.both 991 .L))))) (.W
    313 [3, 5, 11, 13] (.W 625 [3, 7] .L)))) (.W 157 [3] (.B 157 (.W 313 [3, 5, 13] (.both 313 (.W
    625 [3, 7] .L))) (.W 313 [3, 5, 13] (.W 625 [3, 7] .L))))))))
    [37, 31, 3, 7, 13, 19, 79] [61, 5] 61 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [37, 31, 3, 7, 13, 19, 79] [5] 61) : False := by
  by_cases hp : 61 ∈ P
  · exact frontierChunk78 C (incl hs hp (by decide))
  · exact frontierChunk79 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [37, 31, 3, 7, 13, 19, 79] [5] 37) : False := by
  exact frontierChunk80 C (extend (F := []) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [31, 3, 7, 13, 19, 79] [37, 5] 37) : False := by
  exact sound C
    (.W 61 [] (.B 61 (.W 121 [3] (.W 127 [11] (.B 127 (.W 151 [] (.B 151 (.W 157 [] (.B 157 (.W 313 [3,
    7, 11] (.B 313 (.W 487 [] (.both 487 (.W 973 [3, 5, 7] .L))) (.W 487 [] (.both 487 (.W 973 [3,
    7] .L))))) (.W 313 [3, 7, 11] (.W 487 [3] (.both 487 .L))))) (.W 157 [] (.B 157 (.W 313 [3, 11]
    (.B 313 (.W 487 [] (.B 487 (.W 607 [3, 7] (.both 607 .L)) .L)) (.W 487 [] (.both 487 .L)))) (.W
    313 [3, 11] (.W 487 [3] (.both 487 .L))))))) (.W 151 [] (.B 151 (.W 157 [] (.B 157 (.W 313 [3,
    7] (.both 313 (.W 487 [] (.both 487 .L)))) (.W 313 [3, 7] .L))) (.W 157 [] (.both 157 (.W 313
    [3] .L)))))))) (.W 121 [3] (.W 127 [3] (.B 127 (.W 151 [] (.B 151 (.W 157 [] (.B 157 (.W 313 [3,
    7, 11, 13] (.both 313 (.W 625 [3, 7] .L))) (.W 313 [3, 7, 11, 13] .L))) (.W 157 [] (.both 157
    (.W 313 [3, 11, 13] .L))))) (.W 151 [] (.B 151 (.W 157 [] (.both 157 (.W 313 [3, 7, 13] .L)))
    (.W 157 [] (.both 157 (.W 313 [3, 13] .L))))))))))
    [31, 3, 7, 13, 19, 79] [37, 5] 37 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [31, 3, 7, 13, 19, 79] [5] 37) : False := by
  by_cases hp : 37 ∈ P
  · exact frontierChunk81 C (incl hs hp (by decide))
  · exact frontierChunk82 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [31, 3, 7, 13, 19, 79] [5] 31) : False := by
  exact frontierChunk83 C (extend (F := []) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [3, 7, 13, 19, 79] [31, 5] 31) : False := by
  exact sound C
    (.W 37 [] (.B 37 (.W 73 [3] (.B 73 (.W 127 [] (.B 127 (.W 157 [5] (.both 157 (.W 313 [3, 11] .L)))
    (.W 157 [5] (.both 157 (.W 313 [3] .L))))) (.W 127 [] (.B 127 (.W 157 [3] (.both 157 (.W 313 [3,
    5, 11] .L))) (.W 157 [3] (.B 157 (.W 313 [3, 5] .L) .L)))))) (.W 73 [3] (.W 127 [3] (.B 127 (.W
    151 [] (.both 151 .L)) .L)))))
    [3, 7, 13, 19, 79] [31, 5] 31 (by decide +kernel) hs

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [3, 7, 13, 19, 79] [5] 31) : False := by
  by_cases hp : 31 ∈ P
  · exact frontierChunk84 C (incl hs hp (by decide))
  · exact frontierChunk85 C (excl hs hp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [3, 7, 13, 19, 79] [5] 17) : False := by
  exact frontierChunk86 C (extend (F := []) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [3, 7, 13, 19, 79] [5] 9) : False := by
  exact frontierChunk87 C (extend (F := [3]) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [3, 7, 13, 19, 79] [5] 5) : False := by
  exact frontierChunk88 C (extend (F := []) C hs (by decide +kernel))

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem frontierChunk90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hs : St P [3, 7, 13, 19, 79] [5] 3) : False := by
  exact frontierChunk89 C (extend (F := []) C hs (by decide +kernel))

/-- H2 of the reduction in PR 39683, with the explicit bound 63. -/
theorem saturated_five_ledger_bound :
    ∀ m : ℕ, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 5 ∉ P → 2 ^ 19 ∣ m →
      3 ∈ P → 7 ∈ P → 13 ∈ P → 19 ∈ P → 79 ∈ P →
      (∀ p ∈ P, 3 ∣ p + 1 → 1000000 ≤ p) →
      (2 ^ m + 1) * (1 + 5 ^ 2) * ∏ p ∈ P, (p + 1) =
        2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p → m ≤ 63 := by
  intro m P hP h5 _ h3 h7 h13 h19 h79 hsmall E
  by_contra hbound
  have hm : 64 ≤ m := by omega
  have hn5 : ∀ {c : ℕ}, c ≠ 5 → c ∉ ({5} : Finset ℕ) :=
    fun h h' => h (Finset.mem_singleton.mp h')
  have hK := prime_dvd_prime_pow (z := 5) (e := 2) (by norm_num)
  obtain ⟨S1, -, S3, -, -, S6, -, S8⟩ := facts hP hK E
  have hled : ¬ 5 ^ 3 ∣ ∏ p ∈ P, (p + 1) := by
    intro hd
    have hwhole : 5 ^ 3 ∣ 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p := by
      rw [← E]
      exact hd.mul_left _
    have hcomm : 2 ^ (m + 1) * 5 ^ 2 * ∏ p ∈ P, p =
        5 ^ 2 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by ring
    rw [hcomm, show (5 ^ 3 : ℕ) = 5 ^ 2 * 5 by decide] at hwhole
    have hkey := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5 ^ 2) hwhole
    rcases (Nat.prime_five.dvd_mul).mp hkey with hh | hh
    · have hbad := (Nat.prime_dvd_prime_iff_eq Nat.prime_five Nat.prime_two).mp
        (Nat.prime_five.dvd_of_dvd_pow hh)
      omega
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_five.prime _).mp hh
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_five (hP p hp).1).mp hpd
      exact h5 (he ▸ hp)
  have C : Ctx P m :=
    { hP := hP
      E := by exact E
      s1 := fun c hc hc2 hc5 p hp hd => S1 c hc hc2 (hn5 hc5) p hp hd
      s3 := fun c hc hc2 hc5 p hp p' hp' hd hd' => S3 c hc hc2 (hn5 hc5) p hp p' hp' hd hd'
      s6 := fun c hc hc2 hc5 p hp => S6 c hc hc2 (hn5 hc5) p hp
      hc13 := S8 13 (by norm_num) (by norm_num) (hn5 (by norm_num)) (by norm_num)
      led := hled
      noSmallThree := hsmall
      hm := hm }
  refine frontierChunk90 C
    ⟨fun x hx => ?_, by decide, fun y hy => ?_, fun p hp hp3 => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [List.mem_singleton.mp hy]
    exact h5
  · have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end OMA.FiveSquareSpentLedger



/-- In this branch, the exponent of two is bounded, with the even cases
handled by finite certificates verified by the Lean kernel. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨63, fun n h hS he h43 hOdd _ _ hR => ?_⟩
  by_cases hodd : padicValNat 2 n % 2 = 1
  · exfalso
    obtain ⟨hP, h5, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hS
    rw [he] at E
    have h3 : ¬ 3 ∣ padicValNat 2 n := fun hd => by
      have := hOdd hodd 3 Nat.prime_three hd
      omega
    exact o25_final hP h5 E hodd h43 h3
  by_cases h4 : padicValNat 2 n % 4 = 0
  · obtain ⟨hP, h5, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hS
    rw [he] at E
    have hd := OMA.FiveSquareFourDivides.divisibility h4 hR
    obtain ⟨h3, hbig, h13, h7⟩ := OMA.FiveSquareFourDivides.core25_data hP E hd (by omega)
    obtain ⟨h19, h79⟩ := OMA.FiveSquareFourDivides.force_pair five_divisible_leaf_bound hP h5 E hd h43
    exact OMA.FiveSquareSpentLedger.saturated_five_ledger_bound _ _ hP h5 hd h3 h7 h13 h19 h79 hbig E
  · have h2 : padicValNat 2 n % 4 = 2 := by omega
    exact OMA.P_Erdos1052_z5_e2.step_proof h hS he h2
