import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3
import Mathlib

/-! A reduction for the branch of @DPS0340 in which 3 is simple, 5 is absent,
and the binary exponent is 1 modulo 6. The count exclusion of @billylubanski
already rules out exactly two repeats. The finite ranges below apply at every
repeated-prime count and allow pointwise bounds with three primes fixed. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R2

/-- Quantitative bounds on the three least repeated odd primes. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∉ S → 5 ∉ S →
    padicValNat 2 n % 2 = 1 → 7 ≤ padicValNat 2 n →
    ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p < q ∧ q < r ∧
      (∀ t ∈ S, p ≤ t) ∧ (∀ t ∈ S.erase p, q ≤ t) ∧ (∀ t ∈ S \ {p,q}, r ≤ t) ∧
      p < 16*S.card ∧ q < 64*(S.card-1) ∧ r < 256*(S.card-2)

/-- A uniform ceiling for the number of repeated bases in this branch. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 25 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    ¬ 5 ∣ n →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card ≤ K

/-- With the count and the three least repeated primes fixed, bound the
binary exponent for this class. -/
def H3 : Prop :=
  ∀ k p q r : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 25 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    ¬ 5 ∣ n →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card = k → p ∈ S → q ∈ S → r ∈ S → p < q → q < r →
    (∀ t ∈ S, p ≤ t) → (∀ t ∈ S.erase p, q ≤ t) → (∀ t ∈ S \ {p,q}, r ≤ t) →
    p < 16*k → q < 64*(k-1) → r < 256*(k-2) → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3.H2 := by
  classical
  rintro ranks ⟨K,hK⟩ point
  choose G hG using point
  let U := Finset.range (256*K+1)
  refine ⟨∑ k ∈ Finset.range (K+1), ∑ p ∈ U, ∑ q ∈ U, ∑ r ∈ U, G k p q r, ?_⟩
  intro n h S spec many sparse f3 residue a parity vals no5 a5 a7 a11 simple even ord sources
  have kbound := hK n h S spec many sparse f3 residue a parity vals no5 a5 a7 a11 simple even ord sources
  have b3 : 3 ∉ S := by
    intro mem
    have f := (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mp ((spec 3).mp mem).2.2
    omega
  have b5 : 5 ∉ S := fun mem ↦ no5 ((by decide : 5 ∣ 5^2).trans ((spec 5).mp mem).2.2)
  obtain ⟨p,pm,q,qm,r,rm,pq,qr,mp,mq,mr,pb,qb,rb⟩ :=
    ranks n S h spec b3 b5 (by omega) (by omega)
  have solved := hG S.card p q r n h S spec many sparse f3 residue a parity vals no5 a5 a7 a11
    simple even ord sources rfl pm qm rm pq qr mp mq mr pb qb rb
  have pin : p ∈ U := Finset.mem_range.mpr (by omega)
  have qin : q ∈ U := Finset.mem_range.mpr (by omega)
  have rin : r ∈ U := Finset.mem_range.mpr (by omega)
  have kin : S.card ∈ Finset.range (K+1) := Finset.mem_range.mpr (by omega)
  have s1 := Finset.single_le_sum (f := fun z ↦ G S.card p q z) (fun _ _ ↦ Nat.zero_le _) rin
  have s2 := Finset.single_le_sum (f := fun y ↦ ∑ z ∈ U, G S.card p y z) (fun _ _ ↦ Nat.zero_le _) qin
  have s3 := Finset.single_le_sum (f := fun x ↦ ∑ y ∈ U, ∑ z ∈ U, G S.card x y z) (fun _ _ ↦ Nat.zero_le _) pin
  have s4 := Finset.single_le_sum (f := fun k ↦ ∑ x ∈ U, ∑ y ∈ U, ∑ z ∈ U, G k x y z) (fun _ _ ↦ Nat.zero_le _) kin
  exact solved.trans (s1.trans (s2.trans (s3.trans s4)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R2
