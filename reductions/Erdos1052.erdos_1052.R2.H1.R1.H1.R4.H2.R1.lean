import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4

/-!
For each repeated prime dividing 2^a + 1, descend to a divisor 2^b + 1
with a = b*m and m odd. A uniform bound on b restricts the possible primes.
Lifting the exponent then accounts for the additional multiplicity through m.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

/-- Every repeated odd prime dividing the seed already occurs in a bounded-index
factor of the form 2^b + 1. The odd quotient ensures this factor divides the seed. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ a →
    ∀ q ∈ R, q ∣ 2 ^ a + 1 →
      ∃ b m : ℕ, b ≤ B ∧ a = b * m ∧ Odd m ∧ q ∣ 2 ^ b + 1

/-- For each prime separately, some fixed power of it is excluded from the
binary exponent whenever it occurs as a repeated odd prime dividing the seed. -/
def H2 : Prop :=
  ∀ q : ℕ, ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ a → q ∈ R → q ∣ 2 ^ a + 1 → ¬ q ^ k ∣ a

private lemma valuation_of_odd_quotient {q b m : ℕ} (hq : q.Prime) (hodd : q ≠ 2)
    (hm : Odd m) (hd : q ∣ 2 ^ b + 1) :
    (2 ^ (b * m) + 1).factorization q = (2 ^ b + 1).factorization q + m.factorization q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hcop : ¬ q ∣ (2 : ℕ) ^ b := fun h =>
    hodd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  simpa only [Nat.factorization_def _ hq, pow_mul, one_pow] using
    padicValNat.pow_add_pow (p := q) (y := 1) (hq.odd_of_ne_two hodd) hd hcop hm

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4.H2 := by
  classical
  rintro ⟨B, hB⟩ h
  choose k hk using h
  let C := 2 ^ B + 1
  let bound (q : ℕ) := (q + 1) ^ (C + k q)
  refine ⟨∏ q ∈ Finset.range (C + 1), bound q, ?_⟩
  intro n hn S R a hS hR ha _
  let T := R.filter (fun q => q ∣ 2 ^ a + 1)
  let d := ∏ q ∈ T, q ^ n.factorization q
  let g := Nat.gcd d (2 ^ a + 1)
  change g ≤ _
  have hT : T ⊆ n.primeFactors := fun q hq =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hgT : g.primeFactors ⊆ T := by
    rw [← primeFactors_ppart hT]
    exact Nat.primeFactors_mono (Nat.gcd_dvd_left d _) (ppart_ne_zero hT)
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_right d (Nat.succ_pos _)).ne'
  have hlocal (q : ℕ) (hq : q ∈ g.primeFactors) :
      q ≤ C ∧ g.factorization q ≤ C + k q := by
    have hp := Nat.prime_of_mem_primeFactors hq
    obtain ⟨hqR, hd⟩ := Finset.mem_filter.mp (hgT hq)
    obtain ⟨b, m, hb, ham, hm, hbase⟩ := hB n hn hS hR ha q hqR hd
    change a = b * m at ham
    have hsmall : 2 ^ b + 1 ≤ C := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hb) 1
    have hpow := hk q n hn hS hR ha hqR hd
    have hval : a.factorization q < k q :=
      lt_of_not_ge (fun hv => hpow ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hv))
    have hm_dvd : m ∣ a := by rw [ham]; exact dvd_mul_left m b
    have hm_le := (Nat.factorization_le_iff_dvd hm.pos.ne' (by omega : a ≠ 0)).mpr hm_dvd q
    have hseed := valuation_of_odd_quotient hp (Finset.mem_filter.mp hqR).2.1 hm hbase
    have hg_le := (Nat.factorization_le_iff_dvd hg0 (Nat.succ_ne_zero _)).mpr
      (Nat.gcd_dvd_right d (2 ^ a + 1)) q
    change g.factorization q ≤ (2 ^ a + 1).factorization q at hg_le
    rw [← ham] at hseed
    have hbval := Nat.factorization_lt q (Nat.succ_ne_zero (2 ^ b))
    refine ⟨(Nat.le_of_dvd (Nat.succ_pos _) hbase).trans hsmall, ?_⟩
    exact hg_le.trans (hseed.le.trans (Nat.add_le_add (hbval.le.trans hsmall) (hm_le.trans hval.le)))
  calc
    g = ∏ q ∈ g.primeFactors, q ^ g.factorization q := Nat.prod_primeFactors_pow_factorization hg0
    _ ≤ ∏ q ∈ g.primeFactors, bound q := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro q hq
      exact (Nat.pow_le_pow_left (Nat.le_succ q) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos q) (hlocal q hq).2)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_one_le
      · exact fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (hlocal q hq).1)
      · exact fun _ _ => Nat.zero_le _
      · exact fun q _ _ => Nat.one_le_pow _ _ (Nat.succ_pos q)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R4_H2_R1
