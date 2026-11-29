import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4

/-! Every simple prime dividing n divides a shifted prime-power component.
Tracing that divisibility splits the local contribution into three sources.
A bound for each source also bounds q whenever any shift contributes, so only
finitely many of the fixed-modulus counting bounds enter the final product. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

/-- For each fixed core prime, bound the number of simple primes in its
minus-one residue class. The bound may depend on the modulus. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    4 ≤ S.card →
    n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q} →
    (S.filter (fun p => q ∣ p + 1)).card ≤ C

/-- Bound the individual prime powers contributed by divisors of the shifted
two-component. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n q p j : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    4 ≤ S.card →
    n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1) = {q} →
    p ∈ S → p ∣ 2 ^ n.factorization 2 + 1 → 0 < j → q ^ j ∣ p + 1 → q ^ j ≤ A

/-- When the shifted odd core supplies p, its complementary divisor b also
lies in the minus-one residue class modulo the entire contributing power. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n q p b j : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)
    4 ≤ S.card →
    n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1) = {q} →
    p ∈ S → p * b = 1 + q ^ n.factorization q → 0 < j →
    q ^ j ∣ p + 1 → q ^ j ∣ b + 1 → q ^ j ≤ B

/-- Bound prime powers arising from a chain of two simple odd primes:
p divides the half-shift of r, and the power of q divides the shift of p. -/
def H4 : Prop :=
  ∃ D : ℕ, ∀ n q p r j : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t = 1)
    4 ≤ S.card →
    n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1) = {q} →
    p ∈ S → r ∈ S → 2 * p ∣ r + 1 → 0 < j → q ^ j ∣ p + 1 → q ^ j ≤ D

private lemma prime_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) :
    ∃ r ∈ n.primeFactors, p ∣ 1 + r ^ n.factorization r := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  apply ((Nat.prime_of_mem_primeFactors hp).prime.dvd_finsetProd_iff _).mp
  rw [hsum]
  exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) _

private lemma complement_dvd {Q p b m : ℕ} (hm : p * b = 1 + m)
    (hQm : Q ∣ m) (hp : Q ∣ p + 1) : Q ∣ b + 1 := by
  have h : Q ∣ (p + 1) * b := dvd_mul_of_dvd_left hp _
  rw [add_mul, one_mul, hm, show 1 + m + b = m + (b + 1) by omega] at h
  exact (Nat.dvd_add_iff_right hQm).mpr h

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4.H1 := by
  classical
  intro hcount htwo hcore hchain
  choose C hC using hcount
  obtain ⟨A, hA⟩ := htwo
  obtain ⟨B, hB⟩ := hcore
  obtain ⟨D, hD⟩ := hchain
  let M := max 1 (max A (max B D))
  let counts := (Finset.range (M + 1)).sup C
  refine ⟨M ^ counts, ?_⟩
  intro n q hn
  dsimp only
  intro hcard hR _ hq _ _ _ _ hbalance
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let T := S.filter (fun p => q ∣ p + 1)
  let v := fun p : ℕ => (p + 1).factorization q
  change (2 ^ n.factorization 2 + 1).factorization q + ∑ p ∈ S, v p = n.factorization q at hbalance
  change q ^ (∑ p ∈ S, v p) ≤ M ^ counts
  have hM : 1 ≤ M := le_max_left _ _
  have hlocal (p : ℕ) (hp : p ∈ T) : q ^ v p ≤ M := by
    obtain ⟨hpS, hshift⟩ := Finset.mem_filter.mp hp
    have hv : 0 < v p := hq.factorization_pos_of_dvd (by omega) hshift
    have hpow : q ^ v p ∣ p + 1 := Nat.ordProj_dvd _ _
    obtain ⟨r, hr, hd⟩ := prime_source hn (Finset.mem_filter.mp hpS).1
    by_cases hr2 : r = 2
    · subst r
      rw [add_comm] at hd
      exact (hA n q p (v p) hn hcard hR hpS hd hv hpow).trans (by dsimp [M]; omega)
    by_cases hrS : n.factorization r = 1
    · have hrmem : r ∈ S := Finset.mem_filter.mpr ⟨hr, hr2, hrS⟩
      rw [hrS, pow_one, add_comm] at hd
      have hodd := (Nat.prime_of_mem_primeFactors hr).odd_of_ne_two hr2
      obtain ⟨u, hu⟩ := hodd
      have heven : 2 ∣ r + 1 := ⟨u + 1, by omega⟩
      have hcop := Nat.coprime_two_left.mpr
        ((Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpS).1).odd_of_ne_two
          (Finset.mem_filter.mp hpS).2.1)
      exact (hD n q p r (v p) hn hcard hR hpS hrmem
        (hcop.mul_dvd_of_dvd_of_dvd heven hd) hv hpow).trans (by dsimp [M]; omega)
    · have hrR : r ∈ n.primeFactors.filter (fun t => t ≠ 2 ∧ n.factorization t ≠ 1) :=
        Finset.mem_filter.mpr ⟨hr, hr2, hrS⟩
      rw [hR, Finset.mem_singleton] at hrR
      subst r
      obtain ⟨b, hb⟩ := hd
      have hvk : v p ≤ n.factorization q := by
        have := Finset.single_le_sum (f := v) (fun i _ => Nat.zero_le (v i)) hpS
        omega
      have hbdiv := complement_dvd hb.symm (pow_dvd_pow q hvk) hpow
      exact (hB n q p b (v p) hn hcard hR hpS hb.symm hv hpow hbdiv).trans (by dsimp [M]; omega)
  have hsum : ∑ p ∈ T, v p = ∑ p ∈ S, v p := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hout
    exact Nat.factorization_eq_zero_of_not_dvd fun h => hout (Finset.mem_filter.mpr ⟨hp, h⟩)
  rw [← hsum, ← Finset.prod_pow_eq_pow_sum T v q]
  by_cases hT : T.Nonempty
  · obtain ⟨p, hp⟩ := hT
    have hv : 1 ≤ v p := hq.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
    have hqM : q ≤ M := (show q ≤ q ^ v p from
      calc q = q ^ 1 := (pow_one _).symm
           _ ≤ _ := pow_le_pow_right₀ hq.one_le hv).trans (hlocal p hp)
    have hsize : T.card ≤ counts := (hC q n hn hcard hR).trans
      (Finset.le_sup (f := C) (Finset.mem_range.mpr (by omega : q < M + 1)))
    calc
      _ ≤ ∏ _p ∈ T, M := Finset.prod_le_prod' hlocal
      _ = M ^ T.card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_right₀ hM hsize
  · rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.prod_empty]
    exact one_le_pow₀ hM

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H1_R1
