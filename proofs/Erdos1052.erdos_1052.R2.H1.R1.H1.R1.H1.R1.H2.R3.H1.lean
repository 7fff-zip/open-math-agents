import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3
import Mathlib

/-!
For a ≤ 14 the filtered set has at most one element. A prime p of the set divides both
2^a + 1 and 2^d + 1 for some d < a with d ∣ a, so it divides their gcd. Over the finitely
many pairs (a, d) that gcd is 1, 3, 5, 9 or 17, and it is never divisible by two different
primes, so p is fixed by a: it is 5 for a ∈ {6, 10, 14}, 17 for a = 12, and 3 otherwise.
-/

namespace Erdos1052SmallExponentImprimitive

theorem prime_eq_of_small (a p d : ℕ) (ha : a ≤ 14) (hp : p.Prime) (h1 : p ∣ 2 ^ a + 1)
    (hd : d < a) (hda : d ∣ a) (h2 : p ∣ 2 ^ d + 1) :
    p = if a = 6 ∨ a = 10 ∨ a = 14 then 5 else if a = 12 then 17 else 3 := by
  have hg := Nat.dvd_gcd h1 h2
  interval_cases a <;> interval_cases d <;> (try norm_num at hda) <;> norm_num at hg ⊢ <;>
    first
    | exact absurd hg hp.ne_one
    | exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hg
    | exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1
        (hp.dvd_of_dvd_pow (n := 2) (by norm_num; exact hg))

end Erdos1052SmallExponentImprimitive

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro n _
  dsimp only
  intro _ ha
  apply Finset.card_le_one.2
  intro p hp q hq
  obtain ⟨hpR, hpa, -, -, d, hd, hda, hpd⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqR, hqa, -, -, e, he, hea, hqe⟩ := Finset.mem_filter.mp hq
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpR).1
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqR).1
  rw [Erdos1052SmallExponentImprimitive.prime_eq_of_small _ p d ha hpp hpa
      (Finset.mem_range.mp hd) hda hpd,
    Erdos1052SmallExponentImprimitive.prime_eq_of_small _ q e ha hqp hqa
      (Finset.mem_range.mp he) hea hqe]
