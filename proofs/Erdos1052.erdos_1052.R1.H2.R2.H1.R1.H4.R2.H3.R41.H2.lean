import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R2_H3_R41
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R2.H3.R41.H2: the smallest odd prime factor p of a
-- unitary perfect number n, when it divides n exactly once, has p + 1 equal to a power of 2.
--
-- Proof: p + 1 is one factor of the balance equation prod over q^e || n of (1 + q^e) = 2 n
-- (the theorem prod_eq_two_mul of the merged reduction Erdos1052.erdos_1052.R1, which this
-- file's reduction imports), so p + 1 divides 2 n. If p + 1 were not a power of 2 it would
-- have an odd prime factor r; then r divides n, so p <= r by minimality, while p + 1 = r k
-- with k >= 2 (k = 1 would make r = p + 1 even), so 2 r <= p + 1, a contradiction.
-- The same statement is proved on main as Erdos1052.erdos_1052.R1.H2.R5.H1; this is that argument.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R2_H3_R41.H2 := by
  intro n p hn hp hp2 hmin he
  have hpos : 0 < n := hn.2
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simp only [he, pow_one] at h
    rw [add_comm]
    exact h
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hr, hrd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact (by decide : ¬ Odd 2) hrodd
    have hrn : r ∣ n := (hr.dvd_mul.mp (hrd.trans hdvd)).resolve_left
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    have hle : p ≤ r := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩) hr2
    obtain ⟨i, hi⟩ := hpp.odd_of_ne_two hp2
    obtain ⟨j, hj⟩ := hrodd
    obtain ⟨k, hk⟩ := hrd
    have hp3 := hpp.two_le
    rcases k with _ | _ | k
    · omega
    · omega
    · have h2r : r * 2 ≤ r * (k + 1 + 1) := Nat.mul_le_mul_left r (by omega)
      omega
