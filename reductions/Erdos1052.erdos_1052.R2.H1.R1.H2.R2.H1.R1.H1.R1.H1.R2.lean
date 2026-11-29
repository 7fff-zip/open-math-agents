import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Valuation Conservation and Simple-Supplier Order Split for Uniquely Supplied Repeated Primes

Decomposes the uniquely-S-supplied external-supplier branch into:
1. H1: Exact q-adic valuation conservation identity for any repeated odd prime q with a
   unique simple supplier p in S, splitting n.factorization q into the simple contribution
   from p + 1, the dyadic factor 2 ^ v2(n) + 1, and the repeated-prime factors 1 + r ^ vr(n).
2. H2: Linear-S branch where (p + 1).factorization q = 1, forcing the external valuation sum
   to equal n.factorization q - 1 >= 1.
3. H3: Quadratic-S branch where 2 <= (p + 1).factorization q, forcing 2 * q ^ 2 divides p + 1
   and cubic valuation 3 <= n.factorization q by valuation conservation.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R2

/-- Exact q-adic valuation conservation for a repeated odd prime q with a unique simple supplier p in S. -/
def H1 : Prop :=
  ∀ n q p : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x = 1)
    let R := n.primeFactors.filter (fun x => x ≠ 2 ∧ n.factorization x ≠ 1)
    q ∈ R → S.filter (fun x => q ∣ x + 1) = {p} →
    n.factorization q = (p + 1).factorization q +
      (2 ^ (n.factorization 2) + 1).factorization q +
      ∑ r ∈ R, (1 + r ^ (n.factorization r)).factorization q

/-- Linear-S external-supplier branch: simple supplier has exact valuation 1 and external supply carries the rest. -/
def H2 : Prop :=
  ∃ K1a : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
      (∃ p ∈ S, 2 * q ∣ p + 1 ∧ (p + 1).factorization q = 1) ∧
      1 ≤ (2 ^ (n.factorization 2) + 1).factorization q +
        ∑ r ∈ R, (1 + r ^ (n.factorization r)).factorization q ∧
      n.factorization q = 1 + (2 ^ (n.factorization 2) + 1).factorization q +
        ∑ r ∈ R, (1 + r ^ (n.factorization r)).factorization q)).card ≤ K1a

/-- Quadratic-S external-supplier branch: simple supplier has valuation at least 2, forcing cubic valuation on q. -/
def H3 : Prop :=
  ∃ K1b : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    (R.filter (fun q => 5 ≤ q ∧ 3 ≤ n.factorization q ∧
      (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
      (∃ p ∈ S, 2 * q ^ 2 ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1) ∧
      (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)))).card ≤ K1b

/-- Combines exact q-adic valuation conservation with the linear-S and quadratic-S bounds. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro h1
  rintro ⟨K1a, hK1a⟩ ⟨K1b, hK1b⟩
  refine ⟨K1a + K1b, fun n hn => ?_⟩
  dsimp only
  intro hS4
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  set T := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
    (∃ p ∈ S, 2 * q ∣ p + 1) ∧
    (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)))
  set Tlin := R.filter (fun q => 5 ≤ q ∧ 2 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
    (∃ p ∈ S, 2 * q ∣ p + 1 ∧ (p + 1).factorization q = 1) ∧
    1 ≤ (2 ^ (n.factorization 2) + 1).factorization q +
      ∑ r ∈ R, (1 + r ^ (n.factorization r)).factorization q ∧
    n.factorization q = 1 + (2 ^ (n.factorization 2) + 1).factorization q +
      ∑ r ∈ R, (1 + r ^ (n.factorization r)).factorization q)
  set Tquad := R.filter (fun q => 5 ≤ q ∧ 3 ≤ n.factorization q ∧
    (S.filter (fun p => q ∣ p + 1)).card = 1 ∧
    (∃ p ∈ S, 2 * q ^ 2 ∣ p + 1 ∧ 2 * q ^ 2 ≤ p + 1) ∧
    (q ∣ 2 ^ (n.factorization 2) + 1 ∨ ∃ r ∈ R, q ∣ 1 + r ^ (n.factorization r)))
  have hsub : T ⊆ Tlin ∪ Tquad := by
    intro q hq
    obtain ⟨hqR, hq5, hqfac, hcard1, _, hext⟩ := Finset.mem_filter.mp hq
    obtain ⟨hq_pf, hq2, _⟩ := Finset.mem_filter.mp hqR
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
    obtain ⟨p, hSp⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ S.filter (fun x => q ∣ x + 1) := by
      rw [hSp]
      exact Finset.mem_singleton_self p
    obtain ⟨hpS, hq_dvd_p1⟩ := Finset.mem_filter.mp hp_mem
    obtain ⟨hp_pf, hp2, _⟩ := Finset.mem_filter.mp hpS
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have h2_dvd_p1 : 2 ∣ p + 1 := by
      have hp_odd := hpp.eq_two_or_odd.resolve_left hp2
      omega
    have hcop2q : Nat.Coprime 2 q :=
      Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
        hq2 (((Nat.dvd_prime hqp).mp h).resolve_left (by decide)).symm
    have h2q_dvd : 2 * q ∣ p + 1 := hcop2q.mul_dvd_of_dvd_of_dvd h2_dvd_p1 hq_dvd_p1
    have hval : n.factorization q = (p + 1).factorization q +
        (2 ^ (n.factorization 2) + 1).factorization q +
        ∑ r ∈ R, (1 + r ^ (n.factorization r)).factorization q := h1 n q p hn hqR hSp
    have hext_pos :
        1 ≤ (2 ^ (n.factorization 2) + 1).factorization q +
          ∑ r ∈ R, (1 + r ^ (n.factorization r)).factorization q := by
      rcases hext with hdy | ⟨r, hrR, hqr⟩
      · have hdy1 : 1 ≤ (2 ^ (n.factorization 2) + 1).factorization q :=
          (hqp.dvd_iff_one_le_factorization (by positivity)).mp hdy
        omega
      · have hr1 : 1 ≤ (1 + r ^ (n.factorization r)).factorization q :=
          (hqp.dvd_iff_one_le_factorization (by positivity)).mp hqr
        have hr_le :
            (1 + r ^ (n.factorization r)).factorization q ≤
              ∑ x ∈ R, (1 + x ^ (n.factorization x)).factorization q :=
          Finset.single_le_sum
            (f := fun x => (1 + x ^ (n.factorization x)).factorization q)
            (fun _ _ => Nat.zero_le _) hrR
        omega
    have hp1_pos : 1 ≤ (p + 1).factorization q :=
      (hqp.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hq_dvd_p1
    by_cases hlin : (p + 1).factorization q = 1
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ?_)
      refine ⟨hqR, hq5, hqfac, hcard1, ⟨p, hpS, h2q_dvd, hlin⟩, hext_pos, ?_⟩
      omega
    · have hp1_ge2 : 2 ≤ (p + 1).factorization q := by omega
      have hqfac3 : 3 ≤ n.factorization q := by omega
      have hq2_dvd_p1 : q ^ 2 ∣ p + 1 :=
        (pow_dvd_pow q hp1_ge2).trans (Nat.ordProj_dvd (p + 1) q)
      have h2q2_dvd : 2 * q ^ 2 ∣ p + 1 :=
        (hcop2q.pow_right 2).mul_dvd_of_dvd_of_dvd h2_dvd_p1 hq2_dvd_p1
      have h2q2_le : 2 * q ^ 2 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) h2q2_dvd
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hqR, hq5, hqfac3, hcard1, ⟨p, hpS, h2q2_dvd, h2q2_le⟩, hext⟩)
  have h1c : Tlin.card ≤ K1a := hK1a n hn hS4
  have h2c : Tquad.card ≤ K1b := hK1b n hn hS4
  calc T.card
      ≤ (Tlin ∪ Tquad).card := Finset.card_le_card hsub
    _ ≤ Tlin.card + Tquad.card := Finset.card_union_le Tlin Tquad
    _ ≤ K1a + K1b := add_le_add h1c h2c

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R2
