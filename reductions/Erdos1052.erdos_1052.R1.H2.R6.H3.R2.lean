import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

/-!
Write the exponent of two as a = q ^ k * b with q not dividing b.
Fermat gives q ∣ 2 ^ b + 1, so a bound on b also bounds q.
Lifting the exponent and applying the unitary divisor product gives
k + 1 ≤ padicValNat q n. A local multiplicity bound for each of the
finitely many b then bounds k uniformly.

Credit: @bennybuoy
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2

/-- Bound the cofactor left after removing all copies of the forced prime
from the exponent of two. The prime power removed may be arbitrarily large
as far as this bound alone is concerned. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n q b k : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    0 < k → ¬ q ∣ b → padicValNat 2 n = q ^ k * b → q ∣ 2 ^ b + 1 → b ≤ B

/-- Fix a cofactor b. For the finitely many candidate primes dividing
2 ^ b + 1, bound their multiplicities in the unitary perfect number along
the corresponding sequences of exponents b q, b q², and so on. -/
def H2 : Prop :=
  ∀ b : ℕ, ∃ E : ℕ, ∀ n q k : ℕ, Erdos1052.IsUnitaryPerfect n → q.Prime → q ≠ 2 →
    q ∣ 2 ^ b + 1 → ¬ q ∣ b → 0 < k → padicValNat 2 n = q ^ k * b →
    padicValNat q n ≤ E

lemma dvd_cofactor_power {q k b : ℕ} (hq : q.Prime)
    (hd : q ∣ 2 ^ (q ^ k * b) + 1) : q ∣ 2 ^ b + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  rwa [Nat.mul_comm, pow_mul, ZMod.pow_card_pow] at hd

/-- The two-component in the unitary divisor product supplies at least
k + 1 copies of q to n. -/
lemma multiplicity_in_number {n q k b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hne : q ≠ 2) (ha : padicValNat 2 n ≠ 0)
    (he : padicValNat 2 n = q ^ k * b) (hd : q ∣ 2 ^ b + 1) :
    k + 1 ≤ padicValNat q n := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : ¬ q ∣ 2 := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have hodd := hq.odd_of_ne_two hne
  have hlift := padicValNat.pow_add_pow hodd hd
    (fun h => hq2 (hq.dvd_of_dvd_pow h)) (hodd.pow (n := k))
  simp only [one_pow, padicValNat.pow q k, padicValNat_self, mul_one] at hlift
  have hbase : 1 ≤ padicValNat q (2 ^ b + 1) := one_le_padicValNat_of_dvd (by positivity) hd
  have hlower : k + 1 ≤ padicValNat q (2 ^ padicValNat 2 n + 1) := by
    rw [he, Nat.mul_comm, pow_mul, hlift]
    omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn.2.ne'⟩
  have hprod := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
    Nat.factorization_def n Nat.prime_two, Nat.add_comm] at hprod
  have hdvd := ((padicValNat_dvd_iff_le (by positivity)).mpr hlower).trans hprod
  have hval := (padicValNat_dvd_iff_le (Nat.mul_ne_zero (by decide) hn.2.ne')).mp hdvd
  simpa [padicValNat.mul (by decide : 2 ≠ 0) hn.2.ne', padicValNat.eq_zero_of_not_dvd hq2]
    using hval

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H3 := by
  classical
  rintro ⟨B, hB⟩ hlocal
  choose E hE using hlocal
  let K := (Finset.range (B + 1)).sup E
  refine ⟨(2 ^ B + 1) ^ K * B, ?_⟩
  intro n q hn hq hne hqa hsquare
  by_cases ha : padicValNat 2 n = 0
  · simp [ha]
  obtain ⟨k, b, hfree, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd ha q hq.ne_one
  have hk : 0 < k := by
    by_contra! hz
    exact hfree (by simpa [he, Nat.eq_zero_of_le_zero hz] using hqa)
  have hd : q ∣ 2 ^ b + 1 := dvd_cofactor_power hq
    (he ▸ (dvd_pow_self q (by decide : 2 ≠ 0)).trans hsquare)
  have hb := hB n q b k hn hq hne hk hfree he hd
  have hprime : q ≤ 2 ^ B + 1 := (Nat.le_of_dvd (by positivity) hd).trans
    (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hb) 1)
  have hdepth := multiplicity_in_number hn hq hne ha he hd
  have hbound := hE b n q k hn hq hne hd hfree hk he
  have hsup : E b ≤ K := Finset.le_sup (f := E) (Finset.mem_range.mpr (by omega))
  rw [he]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_left hprime k).trans
    (Nat.pow_le_pow_right (by positivity) (by omega : k ≤ K))) hb

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H3_R2
