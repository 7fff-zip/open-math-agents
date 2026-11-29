import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2

/-!
# Even-exponent parity split and seed prime-support inclusion for R1.H2.R1.H1.R3.H1.R2.H3

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R3.H1.R2.H3` separating:
- `H1`: parity partition `S = S_even ∪ S_odd` with exact `v_2(1 + q ^ e) = 1` on `S_even`
  and decomposed 2-adic valuation balance;
- `H2`: seed divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, odd-part factorization, and
  seed prime-support inclusion `(2 ^ a + 1).primeFactors ⊆ S ∪ P`;
from the remaining uniform bound `H3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- For an odd prime `q` and even exponent `e`, `(1 + q ^ e).factorization 2 = 1`. -/
theorem one_add_even_pow_factorization_two {q e : ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (he : Even e) :
    (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨k, hk⟩ := he
  have hpow : q ^ e = (q ^ k) ^ 2 := by
    rw [hk, ← two_mul, pow_mul']
  have hodd : Odd (q ^ k) := (hq.odd_of_ne_two hq2).pow
  obtain ⟨t, ht⟩ := hodd
  have hfac : 1 + (q ^ k) ^ 2 = 2 * (2 * (t * (t + 1)) + 1) := by
    rw [ht]
    ring
  have hnot2 : ¬ 2 ∣ 2 * (t * (t + 1)) + 1 := by omega
  rw [hpow, hfac, Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero]

/-- For any unitary perfect number `n`, the unitary product over `n.primeFactors` equals `2 * n`. -/
theorem prod_unitary_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne', hsum]

/-- Every prime-power `p ^ v_p(n)` (`p` prime, `n ≠ 0`) divides `n`. -/
theorem pow_factorization_dvd_self {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) :
    p ^ n.factorization p ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn0]
  intro q
  rw [hp.factorization_pow, Finsupp.single_apply]
  split_ifs with hq
  · subst hq; exact le_rfl
  · exact Nat.zero_le _

/-- For `n ≠ 0`, `S` and `P` are disjoint and partition `n.primeFactors.erase 2`. -/
theorem union_S_P_eq_erase_two {n : ℕ} (hn0 : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    Disjoint S (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)) ∧
    S ∪ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) = n.primeFactors.erase 2 := by
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have hdisj : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro p hpS hpP
    obtain ⟨hpr, _, hsq⟩ := (hS p).mp hpS
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hpr.ne_zero) hn0).mpr hsq p
    rw [hpr.factorization_pow, Finsupp.single_eq_same] at hle
    have h1 := (Finset.mem_filter.mp hpP).2.2
    omega
  refine ⟨hdisj, ?_⟩
  ext p
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_filter, P]
  constructor
  · rintro (hpS | ⟨hpf, hp2, -⟩)
    · obtain ⟨hpr, hp2, hsq⟩ := (hS p).mp hpS
      exact ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpr, dvd_trans ⟨p, by ring⟩ hsq, hn0⟩⟩
    · exact ⟨hp2, hpf⟩
  · rintro ⟨hp2, hpf⟩
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have h1 : 1 ≤ n.factorization p :=
      (hpr.dvd_iff_one_le_factorization hn0).mp (Nat.dvd_of_mem_primeFactors hpf)
    by_cases hf1 : n.factorization p = 1
    · exact Or.inr ⟨hpf, hp2, hf1⟩
    · have h2 : 2 ≤ n.factorization p := by omega
      have hdvd : p ^ 2 ∣ n :=
        dvd_trans (Nat.pow_dvd_pow p h2) (pow_factorization_dvd_self hn0 hpr)
      exact Or.inl ((hS p).mpr ⟨hpr, hp2, hdvd⟩)

/-- Parity partition of `S` into `S_even` and `S_odd`, unit 2-adic weight on `S_even`,
and decomposed 2-adic conservation identity. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let S_even := S.filter (fun q => Even (n.factorization q))
    let S_odd := S.filter (fun q => Odd (n.factorization q))
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    Disjoint S_even S_odd ∧
    S_even ∪ S_odd = S ∧
    (∀ q ∈ S_even, (1 + q ^ n.factorization q).factorization 2 = 1) ∧
    padicValNat 2 n + 1 =
      S_even.card +
      (∑ q ∈ S_odd, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ P, (1 + p).factorization 2)

/-- Seed divisibility `2 ^ a + 1 ∣ n / 2 ^ a`, odd-part product equality, and prime-support
inclusion `(2 ^ a + 1).primeFactors ⊆ S ∪ P`. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := padicValNat 2 n
    1 ≤ a →
    (2 ^ a + 1) ∣ n / 2 ^ a ∧
    (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ a ∧
    (2 ^ a + 1).primeFactors ⊆ S ∪ P

/-- Uniform bound on `padicValNat 2 n` carrying parity-split 2-adic conservation and
seed prime-support invariants. -/
def H3 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    let S_even := S.filter (fun q => Even (n.factorization q))
    let S_odd := S.filter (fun q => Odd (n.factorization q))
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    1 ≤ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      2 * d ∣ z - 1 ∧ 2 * d + 1 ≤ z ∧ d.factorization 2 = (padicValNat 2 n).factorization 2) →
    Disjoint S_even S_odd →
    S_even ∪ S_odd = S →
    (∀ q ∈ S_even, (1 + q ^ n.factorization q).factorization 2 = 1) →
    padicValNat 2 n + 1 =
      S_even.card +
      (∑ q ∈ S_odd, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ P, (1 + p).factorization 2) →
    (2 ^ padicValNat 2 n + 1) ∣ n / 2 ^ padicValNat 2 n →
    (∏ q ∈ S, q ^ n.factorization q) * (∏ p ∈ P, p) = n / 2 ^ padicValNat 2 n →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ S ∪ P →
    padicValNat 2 n ≤ A₁

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2.H3 := by
  intro h1 h2 h3
  obtain ⟨A₁, hA⟩ := h3
  refine ⟨A₁, fun n hn hnsq S hS hnot hseed ha1 hsum2 hfer => ?_⟩
  obtain ⟨hdisj, hunion, hev1, hdecomp⟩ := h1 n hn S hS hsum2
  obtain ⟨hdvd_seed, hpart, hsupp⟩ := h2 n hn S hS ha1
  exact hA n hn hnsq S hS hnot hseed ha1 hsum2 hfer
    hdisj hunion hev1 hdecomp hdvd_seed hpart hsupp

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2
