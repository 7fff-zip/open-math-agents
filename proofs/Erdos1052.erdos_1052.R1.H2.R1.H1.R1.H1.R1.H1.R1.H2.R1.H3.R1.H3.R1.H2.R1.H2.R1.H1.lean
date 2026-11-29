import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1. Its hypothesis is defined in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.lean (already imported).
-- A step can only be proved: there is no disproof form.
--
-- Odd exponent M in the balance (2^M+1) * 256 * prod (q+1) = 2^(M+1) * 243 * prod q over a set P
-- of primes other than 2, 3: M has at most 4 distinct prime factors.  A 3-adic count with an
-- injection.  The right side holds exactly five factors 3.  On the left:
--   * 3 | 2^M+1, and 9 | 2^M+1 when 3 | M;
--   * every prime p | M other than 3 pays one more factor 3 through its own member c(p) of P with
--     3 | c(p)+1:  W = (2^p+1)/3 is 3 mod 8 and all its prime factors are 1 or 3 mod 8 (-2 is a
--     square), so W has a prime factor q = 3 mod 8, q is not 3 (9 does not divide 2^p+1), q is in
--     P.  If q = 2 mod 3 take c = q.  Otherwise q+1 = 4m with m odd and m = 2 mod 3, so m has a
--     prime factor s = 2 mod 3, s is in P, take c = s.
--   * p -> c(p) is injective: q has order 2p, so q determines p; a prime of P divides at most one
--     q+1 and a prime dividing 2^M+1 divides no q+1 (lemma facts of the reduction R1.H2.R1.H1.R1).
-- Hence 1 + (number of prime factors of M) <= 5.

namespace S44Odd

open Finset

/-- An odd prime factor of `2^p+1`, `p` odd, is 1 or 3 mod 8 (`-2` is a square). -/
theorem mod8_of_dvd {p q : ℕ} (hp : Odd p) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ p + 1) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have : Fact q.Prime := ⟨hq⟩
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ p + 1) q).mpr hd
  push_cast at h0
  obtain ⟨k, rfl⟩ := hp
  have hsq : IsSquare (-2 : ZMod q) := by
    refine ⟨(2 : ZMod q) ^ (k + 1), ?_⟩
    have h1 : (2 : ZMod q) ^ (2 * k + 1) = -1 := eq_neg_of_add_eq_zero_left h0
    calc (-2 : ZMod q) = 2 * (-1) := by ring
      _ = 2 * 2 ^ (2 * k + 1) := by rw [h1]
      _ = 2 ^ (k + 1) * 2 ^ (k + 1) := by ring
  exact (ZMod.exists_sq_eq_neg_two_iff hq2).mp hsq

/-- A number 3 mod 8 whose prime factors are all 1 or 3 mod 8 has a prime factor 3 mod 8. -/
theorem exists_prime_mod8 : ∀ N : ℕ, N % 8 = 3 →
    (∀ q : ℕ, q.Prime → q ∣ N → q % 8 = 1 ∨ q % 8 = 3) →
    ∃ q, q.Prime ∧ q ∣ N ∧ q % 8 = 3 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN hall
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    rcases hall _ hq hqd with h1 | h3
    · obtain ⟨k, hk⟩ := hqd
      have hk3 : k % 8 = 3 := by
        have hmul : (N.minFac * k) % 8 = 3 := by rw [← hk]; exact hN
        rw [Nat.mul_mod, h1] at hmul
        omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp3⟩ := ih k hklt hk3
        (fun q hq' hqk => hall q hq' (hqk.trans (Dvd.intro_left _ hk.symm)))
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp3⟩
    · exact ⟨_, hq, hqd, h3⟩

/-- `9` does not divide `2^p+1` when `p` is odd and prime to 3. -/
theorem not_nine_dvd {p : ℕ} (hp : Odd p) (h3 : ¬ 3 ∣ p) : ¬ 9 ∣ 2 ^ p + 1 := by
  have period : 2 ^ p % 9 = 2 ^ (p % 6) % 9 := by
    conv_lhs => rw [← Nat.mod_add_div p 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 6)]
    norm_num
  have hodd : p % 2 = 1 := Nat.odd_iff.mp hp
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  intro h
  rcases h6 with h6 | h6 <;> rw [h6] at period <;> norm_num at period <;> omega

theorem pow_add_one_dvd {d M : ℕ} (hM : Odd M) (h : d ∣ M) : 2 ^ d + 1 ∣ 2 ^ M + 1 := by
  obtain ⟨k, rfl⟩ := h
  have hk : Odd k := hM.of_dvd_nat (dvd_mul_left k d)
  have := Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 hk
  rw [one_pow, ← pow_mul] at this
  exact this

/-- A prime other than 3 divides `2^p+1` for at most one prime `p`. -/
theorem same_exponent {p p' q : ℕ} (hp : p.Prime) (hp' : p'.Prime) (hq : q.Prime) (hq3 : q ≠ 3)
    (h : q ∣ 2 ^ p + 1) (h' : q ∣ 2 ^ p' + 1) : p = p' := by
  by_contra hne
  have : Fact q.Prime := ⟨hq⟩
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ p + 1) q).mpr h
  have h0' := (ZMod.natCast_eq_zero_iff (2 ^ p' + 1) q).mpr h'
  push_cast at h0 h0'
  have e1 : (2 : ZMod q) ^ (2 * p) = 1 := by
    have e : (2 : ZMod q) ^ p = -1 := eq_neg_of_add_eq_zero_left h0
    rw [show 2 * p = p * 2 by ring, pow_mul, e]; norm_num
  have e2 : (2 : ZMod q) ^ (2 * p') = 1 := by
    have e : (2 : ZMod q) ^ p' = -1 := eq_neg_of_add_eq_zero_left h0'
    rw [show 2 * p' = p' * 2 by ring, pow_mul, e]; norm_num
  have e3 : (2 : ZMod q) ^ Nat.gcd (2 * p) (2 * p') = 1 := pow_gcd_eq_one.mpr ⟨e1, e2⟩
  rw [Nat.gcd_mul_left, ((Nat.coprime_primes hp hp').mpr hne).gcd_eq_one] at e3
  have h3 : ((3 : ℕ) : ZMod q) = 0 := by
    push_cast
    linear_combination e3
  have hq3' : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3
  exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hq3')

theorem three_count {M k : ℕ} {P : Finset ℕ} (qp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (h : 3 ^ k ∣ 2 ^ (M + 1) * 243 * ∏ q ∈ P, q) : k ≤ 5 := by
  have c1 : Nat.Coprime (3 ^ k) (2 ^ (M + 1)) := Nat.Coprime.pow k (M + 1) (by norm_num)
  have c2 : Nat.Coprime (3 ^ k) (∏ q ∈ P, q) := Nat.Coprime.prod_right (fun q hq =>
    Nat.Coprime.pow_left k
      ((Nat.coprime_primes Nat.prime_three (qp q hq).1).mpr (Ne.symm (qp q hq).2.2)))
  have e : 2 ^ (M + 1) * 243 * ∏ q ∈ P, q = 243 * (2 ^ (M + 1) * ∏ q ∈ P, q) := by ring
  rw [e] at h
  have h243 : 3 ^ k ∣ 3 ^ 5 := (c1.mul_right c2).dvd_of_dvd_mul_right h
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h243

theorem odd_bound (M : ℕ) (P : Finset ℕ) (hM : Odd M)
    (qp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ M + 1) * 256 * (∏ q ∈ P, (q + 1)) = 2 ^ (M + 1) * 243 * (∏ q ∈ P, q)) :
    M.primeFactors.card ≤ 4 := by
  classical
  obtain ⟨succ_mem, seed, inj, nosucc, -, -, -, -⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (N := {3})
      (fun p h => ⟨(qp p h).1, (qp p h).2.1⟩)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have key : ∀ p ∈ M.primeFactors.erase 3, ∃ c : ℕ, c ∈ P.filter (fun c => 3 ∣ c + 1) ∧
      ∃ q : ℕ, q.Prime ∧ q ≠ 3 ∧ q ∣ 2 ^ p + 1 ∧ q ∣ 2 ^ M + 1 ∧ q ∈ P ∧
        (c = q ∨ c ∣ q + 1) := by
    intro p hpT
    obtain ⟨hp3, hpM⟩ := Finset.mem_erase.mp hpT
    have hpp := Nat.prime_of_mem_primeFactors hpM
    have hpd := Nat.dvd_of_mem_primeFactors hpM
    have hpodd : Odd p := hM.of_dvd_nat hpd
    have hp5 : 5 ≤ p := by
      have h2 := hpp.two_le
      have hodd := Nat.odd_iff.mp hpodd
      omega
    obtain ⟨W, hW⟩ : 3 ∣ 2 ^ p + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow 2 1 hpodd
      rw [one_pow] at this
      exact this
    have h8 : 2 ^ 3 ∣ 2 ^ p := pow_dvd_pow 2 (by omega)
    norm_num at h8
    have hW8 : W % 8 = 3 := by omega
    have hW3 : ¬ 3 ∣ W := by
      rintro ⟨u, hu⟩
      apply not_nine_dvd hpodd
        (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h).symm)
      exact ⟨u, by rw [hW, hu]; ring⟩
    have hall : ∀ q : ℕ, q.Prime → q ∣ W → q % 8 = 1 ∨ q % 8 = 3 := by
      intro q hq hqW
      have hq2 : q ≠ 2 := by
        rintro rfl
        obtain ⟨u, hu⟩ := hqW
        omega
      exact mod8_of_dvd hpodd hq hq2 (hqW.trans ⟨3, by rw [hW]; ring⟩)
    obtain ⟨q, hq, hqW, hq8⟩ := exists_prime_mod8 W hW8 hall
    have hq3 : q ≠ 3 := by rintro rfl; exact hW3 hqW
    have hq2 : q ≠ 2 := by rintro rfl; omega
    have hqp : q ∣ 2 ^ p + 1 := hqW.trans ⟨3, by rw [hW]; ring⟩
    have hqM : q ∣ 2 ^ M + 1 := hqp.trans (pow_add_one_dvd hM hpd)
    have hqN : q ∉ ({3} : Finset ℕ) := by simpa using hq3
    have hqP : q ∈ P := seed q hq hq2 hqN hqM
    by_cases hq32 : q % 3 = 2
    · exact ⟨q, Finset.mem_filter.mpr ⟨hqP, by omega⟩, q, hq, hq3, hqp, hqM, hqP, Or.inl rfl⟩
    · have hq31 : q % 3 = 1 := by
        have h0 : q % 3 ≠ 0 := by
          intro h
          exact hq3
            ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero h)).symm
        omega
      obtain ⟨m, hm⟩ : ∃ m, q + 1 = 4 * m := ⟨(q + 1) / 4, by omega⟩
      have hm3 : m % 3 = 2 := by omega
      obtain ⟨s, hs, hsm, hs3⟩ :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 m hm3
      have hs2 : s ≠ 2 := by
        rintro rfl
        obtain ⟨u, hu⟩ := hsm
        omega
      have hsN : s ∉ ({3} : Finset ℕ) := by
        simp only [Finset.mem_singleton]
        rintro rfl
        omega
      have hsq : s ∣ q + 1 := hsm.trans ⟨4, by omega⟩
      have hsP : s ∈ P := succ_mem s hs hs2 hsN q hqP hsq
      exact ⟨s, Finset.mem_filter.mpr ⟨hsP, by omega⟩, q, hq, hq3, hqp, hqM, hqP, Or.inr hsq⟩
  choose! f hf using key
  have hcard : (M.primeFactors.erase 3).card ≤ (P.filter (fun c => 3 ∣ c + 1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      exact Finset.mem_coe.mpr (hf p (Finset.mem_coe.mp hp)).1
    · intro p hp p' hp' heq
      have hp1 := Finset.mem_coe.mp hp
      have hp1' := Finset.mem_coe.mp hp'
      obtain ⟨hcC, q, hq, hq3, hqp, hqM, hqP, hcq⟩ := hf p hp1
      obtain ⟨hcC', q', hq', hq3', hqp', hqM', hqP', hcq'⟩ := hf p' hp1'
      have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp1)
      have hpp' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp1')
      have hcP := (Finset.mem_filter.mp hcC).1
      have hc := (qp _ hcP).1
      have hc2 := (qp _ hcP).2.1
      have hcN : f p ∉ ({3} : Finset ℕ) := by simpa using (qp _ hcP).2.2
      rw [← heq] at hcq'
      have hqq : q = q' := by
        rcases hcq with h | h
        · rcases hcq' with h' | h'
          · exact h.symm.trans h'
          · exact absurd h' (nosucc (f p) hc hc2 hcN (by rw [h]; exact hqM) q' hqP')
        · rcases hcq' with h' | h'
          · exact absurd h (nosucc (f p) hc hc2 hcN (by rw [h']; exact hqM') q hqP)
          · exact inj (f p) hc hc2 hcN q hqP q' hqP' h h'
      subst hqq
      exact same_exponent hpp hpp' hq hq3 hqp hqp'
  have hCprod : 3 ^ (P.filter (fun c => 3 ∣ c + 1)).card ∣ ∏ q ∈ P, (q + 1) := by
    have h1 : ∏ _c ∈ P.filter (fun c => 3 ∣ c + 1), 3 ∣
        ∏ c ∈ P.filter (fun c => 3 ∣ c + 1), (c + 1) :=
      Finset.prod_dvd_prod_of_dvd _ _ (fun c hc => (Finset.mem_filter.mp hc).2)
    rw [Finset.prod_const] at h1
    exact h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have h3 : 3 ∣ 2 ^ M + 1 := by
    have := Odd.nat_add_dvd_pow_add_pow 2 1 hM
    rw [one_pow] at this
    exact this
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact absurd hM (by decide)
  by_cases h3M : 3 ∣ M
  · have h9 : 3 ^ 2 ∣ 2 ^ M + 1 := by
      have := pow_add_one_dvd hM h3M
      norm_num at this ⊢
      exact this
    have hdiv : 3 ^ (2 + (P.filter (fun c => 3 ∣ c + 1)).card) ∣
        2 ^ (M + 1) * 243 * ∏ q ∈ P, q := by
      rw [← E, pow_add]
      exact mul_dvd_mul (h9.mul_right 256) hCprod
    have hk := three_count qp hdiv
    have h3mem : 3 ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3M, hM0⟩
    have := Finset.card_erase_add_one h3mem
    omega
  · have hdiv : 3 ^ (1 + (P.filter (fun c => 3 ∣ c + 1)).card) ∣
        2 ^ (M + 1) * 243 * ∏ q ∈ P, q := by
      rw [← E, pow_add, pow_one]
      exact mul_dvd_mul (h3.mul_right 256) hCprod
    have hk := three_count qp hdiv
    have h3mem : 3 ∉ M.primeFactors := fun h => h3M (Nat.dvd_of_mem_primeFactors h)
    rw [Finset.erase_eq_of_notMem h3mem] at hcard
    omega

end S44Odd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro M P hM qp E
  exact S44Odd.odd_bound M P hM qp E
