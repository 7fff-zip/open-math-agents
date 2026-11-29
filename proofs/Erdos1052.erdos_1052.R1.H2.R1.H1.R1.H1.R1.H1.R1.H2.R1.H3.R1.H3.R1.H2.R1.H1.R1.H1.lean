import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.H1. Its hypothesis is defined in reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H3.R1.H2.R1.H1.R1.lean (already imported).
-- A step can only be proved: there is no disproof form.
--
-- Distinct successors.  F = 2^(2^t)+1, t >= 2, and the balance equation
--   F * 256 * prod (q+1) = 2^(2^t+1) * 243 * prod q   over a set Q of primes other than 2, 3.
-- Every r in Q with r | F, r = 3 mod 5, r = 1 mod 3 gets a prime s = s(r) in Q with s not dividing F,
-- s = 2 or 3 mod 5, and the map r -> s(r) is injective:
--   * r | F makes -1 a square mod r, so r = 1 mod 4 and r + 1 = 2 m with m odd;
--   * m = 2 mod 5 and 3 does not divide m, so m has a prime factor s = 2 or 3 mod 5, s not 2, 3;
--   * s divides the left side, so s is in Q (lemma facts of the reduction R1.H2.R1.H1.R1);
--   * s occurs once on the right side, so s cannot divide F as well, nor a second r' + 1.

namespace S44Succ

open Finset

/-- A number that is 2 or 3 mod 5 has a prime factor that is 2 or 3 mod 5. -/
theorem exists_prime_mod5 : ∀ N : ℕ, (N % 5 = 2 ∨ N % 5 = 3) →
    ∃ p, p.Prime ∧ p ∣ N ∧ (p % 5 = 2 ∨ p % 5 = 3) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hq := Nat.minFac_prime hN1
    have hqd := Nat.minFac_dvd N
    by_cases h2 : N.minFac % 5 = 2 ∨ N.minFac % 5 = 3
    · exact ⟨_, hq, hqd, h2⟩
    · have h5 : N.minFac % 5 ≠ 0 := by
        intro h
        have : 5 ∣ N := (Nat.dvd_of_mod_eq_zero h).trans hqd
        omega
      have h1 : N.minFac % 5 = 1 ∨ N.minFac % 5 = 4 := by omega
      obtain ⟨k, hk⟩ := hqd
      have hk2 : k % 5 = 2 ∨ k % 5 = 3 := by
        have hmul : (N.minFac * k) % 5 = 2 ∨ (N.minFac * k) % 5 = 3 := by rw [← hk]; exact hN
        rw [Nat.mul_mod] at hmul
        rcases h1 with h1 | h1 <;> rw [h1] at hmul <;> omega
      have hklt : k < N := by
        have := hq.two_le
        have hk0 : 0 < k := by omega
        calc k < N.minFac * k := by nlinarith
          _ = N := hk.symm
      obtain ⟨p, hp, hpd, hp2⟩ := ih k hklt hk2
      exact ⟨p, hp, hpd.trans (Dvd.intro_left _ hk.symm), hp2⟩

/-- A prime divisor of a Fermat number `2^(2^t)+1`, `1 ≤ t`, is 1 mod 4. -/
theorem fermat_factor_mod4 {t r : ℕ} (ht : 1 ≤ t) (hr : r.Prime) (hd : r ∣ 2 ^ (2 ^ t) + 1) :
    r % 4 = 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ t) + 1) r).mpr hd
  push_cast at h0
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hsq : IsSquare (-1 : ZMod r) := by
    refine ⟨(2 : ZMod r) ^ (2 ^ k), ?_⟩
    rw [← pow_add, ← two_mul, ← pow_succ']
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · subst h
      have : 2 ∣ 2 ^ (2 ^ (k + 1)) := dvd_pow_self 2 (by positivity)
      omega
    · exact h
  omega

theorem distinct_successors (t : ℕ) (Q : Finset ℕ) (ht : 2 ≤ t)
    (qp : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (E : (2 ^ (2 ^ t) + 1) * 256 * (∏ q ∈ Q, (q + 1)) = 2 ^ (2 ^ t + 1) * 243 * (∏ q ∈ Q, q)) :
    (Q.filter (fun r => r ∣ 2 ^ (2 ^ t) + 1 ∧ r % 5 = 3 ∧ r % 3 ≠ 2)).card ≤
      (Q.filter (fun s => ¬ s ∣ 2 ^ (2 ^ t) + 1 ∧ (s % 5 = 2 ∨ s % 5 = 3))).card := by
  classical
  obtain ⟨succ_mem, -, inj, nosucc, -, -, -, -⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (N := {3})
      (fun p h => ⟨(qp p h).1, (qp p h).2.1⟩)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e := 5) Nat.prime_three) E
  have key : ∀ r ∈ Q.filter (fun r => r ∣ 2 ^ (2 ^ t) + 1 ∧ r % 5 = 3 ∧ r % 3 ≠ 2),
      ∃ s : ℕ, s.Prime ∧ s ∣ r + 1 ∧ (s % 5 = 2 ∨ s % 5 = 3) ∧ s ≠ 2 ∧ s ≠ 3 := by
    intro r hr
    obtain ⟨hrQ, hrF, hr5, hr3⟩ := Finset.mem_filter.mp hr
    have hrp := (qp r hrQ).1
    have hr4 : r % 4 = 1 := fermat_factor_mod4 (by omega) hrp hrF
    have hr3' : r % 3 = 1 := by
      have h0 : r % 3 ≠ 0 := by
        intro h
        have h3 : 3 ∣ r := Nat.dvd_of_mod_eq_zero h
        exact (qp r hrQ).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp h3).symm
      omega
    obtain ⟨m, hm⟩ : ∃ m, r + 1 = 2 * m := ⟨(r + 1) / 2, by omega⟩
    have hm5 : m % 5 = 2 := by omega
    obtain ⟨s, hs, hsd, hs5⟩ := exists_prime_mod5 m (Or.inl hm5)
    refine ⟨s, hs, hsd.trans ⟨2, by omega⟩, hs5, ?_, ?_⟩
    · rintro rfl
      obtain ⟨c, hc⟩ := hsd
      omega
    · rintro rfl
      obtain ⟨c, hc⟩ := hsd
      omega
  choose! f hf using key
  apply Finset.card_le_card_of_injOn f
  · intro r hr
    obtain ⟨hs, hsd, hs5, hs2, hs3⟩ := hf r hr
    have hrQ := (Finset.mem_filter.mp hr).1
    have hsN : f r ∉ ({3} : Finset ℕ) := by simpa using hs3
    have hsQ : f r ∈ Q := succ_mem (f r) hs hs2 hsN r hrQ hsd
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hsQ, ?_, hs5⟩)
    intro hsF
    exact nosucc (f r) hs hs2 hsN hsF r hrQ hsd
  · intro r hr r' hr' heq
    have hr1 := Finset.mem_coe.mp hr
    have hr1' := Finset.mem_coe.mp hr'
    obtain ⟨hs, hsd, hs5, hs2, hs3⟩ := hf r hr1
    obtain ⟨hs', hsd', hs5', hs2', hs3'⟩ := hf r' hr1'
    have hsN : f r ∉ ({3} : Finset ℕ) := by simpa using hs3
    exact inj (f r) hs hs2 hsN r (Finset.mem_filter.mp hr1).1 r' (Finset.mem_filter.mp hr1').1
      hsd (heq ▸ hsd')

end S44Succ

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro t Q ht qp F E
  exact S44Succ.distinct_successors t Q ht qp E
