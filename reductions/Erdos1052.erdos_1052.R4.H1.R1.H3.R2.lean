import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1

/-!
In the balance product for a unitary perfect number, each odd prime occurring
once in `n` occurs in exactly one factor `a = 1 + q ^ n.factorization q`.
If we remove the simple odd primes from `2 * n`, such a factor no longer
divides the remaining product. This gives a divisibility test for the
contributing repeated components. Within one component the relevant primes
have exponent one in `a` and are absent from `2 * n / a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2

/-- Remove all simple odd prime factors from the right side of the balance
equation. Bound the number of repeated odd components whose successor fails
to divide what is left. This test uses only the binary and repeated components. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let m := 2 * ∏ r ∈ n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r),
      r ^ n.factorization r
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ¬ (1 + q ^ n.factorization q) ∣ m)).card ≤ K

/-- For one repeated odd component, bound the odd primes occurring once in
its successor and absent from the complementary factor of the balance product. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      let a := 1 + q ^ n.factorization q
      (a.primeFactors.filter (fun p => p ≠ 2 ∧ a.factorization p = 1 ∧
        ¬ p ∣ (2 * n / a))).card ≤ L

lemma simple_prime_not_dvd_retained_part {p n : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hs : n.factorization p = 1) :
    ¬ p ∣ 2 * ∏ r ∈ n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r),
      r ^ n.factorization r := by
  intro hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  · obtain ⟨r, hr, hdvd⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
    obtain ⟨hrn, hret⟩ := Finset.mem_filter.mp hr
    have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hrn)).mp
      (hp.dvd_of_dvd_pow hdvd)
    subst r
    omega

lemma simple_prime_in_factor {n a p : ℕ} (hn : n ≠ 0) (ha : a ∣ 2 * n)
    (hp : p.Prime) (hodd : p ≠ 2) (hd : p ∣ a) :
    n.factorization p = 1 ↔ a.factorization p = 1 ∧ ¬ p ∣ (2 * n / a) := by
  have hn' : 2 * n ≠ 0 := mul_ne_zero (by decide) hn
  have he : a * (2 * n / a) = 2 * n := Nat.mul_div_cancel' ha
  have ha' : a ≠ 0 := left_ne_zero_of_mul (he ▸ hn')
  have hc : 2 * n / a ≠ 0 := right_ne_zero_of_mul (he ▸ hn')
  have htwo : ¬ p ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hv := congrArg (fun t : ℕ => t.factorization p) he
  simp only [Nat.factorization_mul ha' hc, Nat.factorization_mul (by decide : 2 ≠ 0) hn,
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd htwo, zero_add] at hv
  have hpos := (hp.dvd_iff_one_le_factorization ha').mp hd
  rw [hp.dvd_iff_one_le_factorization hc]
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H3 := by
  rintro ⟨K, hK⟩ ⟨L, hL⟩
  refine ⟨K * L, fun n hn _ => ?_⟩
  let m := 2 * ∏ r ∈ n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r),
    r ^ n.factorization r
  let a := fun q => 1 + q ^ n.factorization q
  let sources := n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ ¬ a q ∣ m)
  let primes := fun q => (a q).primeFactors.filter (fun p => p ≠ 2 ∧
    (a q).factorization p = 1 ∧ ¬ p ∣ (2 * n / a q))
  apply le_trans (Finset.card_le_card (t := sources.biUnion primes) ?_)
  · apply (Finset.card_biUnion_le_card_mul sources primes L ?_).trans
    · exact Nat.mul_le_mul_right L (hK n hn)
    · intro q hq
      obtain ⟨hqn, hq2, he, _⟩ := Finset.mem_filter.mp hq
      exact hL n hn q hqn hq2 he
  · intro p hmem
    obtain ⟨hpn, hp2, hp1, q, hqn, hq2, he, _, hd⟩ := Finset.mem_filter.mp hmem
    have hp := Nat.prime_of_mem_primeFactors hpn
    have ha : a q ∣ 2 * n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
      exact Finset.dvd_prod_of_mem a hqn
    have hactive : ¬ a q ∣ m := fun h =>
      simple_prime_not_dvd_retained_part hp hp2 hp1 (hd.trans h)
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_filter.mpr ⟨hqn, hq2, he, hactive⟩, ?_⟩
    apply Finset.mem_filter.mpr
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by dsimp [a]; omega⟩, hp2,
      (simple_prime_in_factor hn.2.ne' ha hp hp2 hd).mp hp1⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2
