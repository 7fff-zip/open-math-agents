import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1

/-!
Assign each odd prime power with odd exponent at least three to the least prime
of its odd quotient after dividing out the factor one plus the base. The balance
equation bounds each fiber by the exponent of its assigned prime in the perfect
number. Thus only repeated primes require a separate bound on fiber size.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2

/-- Bound the number of distinct least prime divisors of the odd quotients. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q))
    (S.image (fun q => ((1 + q ^ n.factorization q) / (1 + q)).minFac)).card ≤ K

/-- For a repeated odd prime divisor of n, bound the number of quotients
having that prime as their least prime divisor. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p : ℕ,
    p.Prime → p ≠ 2 → 2 ≤ n.factorization p →
    let S := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q))
    (S.filter (fun q => ((1 + q ^ n.factorization q) / (1 + q)).minFac = p)).card ≤ M

lemma quotient_prime {q e : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : 3 ≤ e) (ho : Odd e) :
    let p := ((1 + q ^ e) / (1 + q)).minFac
    p.Prime ∧ p ≠ 2 ∧ p ∣ 1 + q ^ e := by
  obtain ⟨t, ht, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R4_H2_R1.one_add_pow_odd_eq_mul_odd
    (hq.odd_of_ne_two hq2) ho
  have hlt : q < q ^ e := by
    simpa using (Nat.pow_lt_pow_right hq.one_lt (show 1 < e by omega))
  have ht1 : t ≠ 1 := by
    rintro rfl
    simp at hprod
    omega
  have hdiv : (1 + q ^ e) / (1 + q) = t := by
    rw [hprod, Nat.mul_div_cancel_left _ (by omega)]
  dsimp only
  rw [hdiv]
  refine ⟨Nat.minFac_prime ht1, ?_, ?_⟩
  · intro h
    have hd := Nat.minFac_dvd t
    rw [h] at hd
    obtain ⟨k, hk⟩ := ht
    omega
  · rw [hprod]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd t) _

/-- Each selected component contributes one copy of p to the unitary divisor sum.
For odd p the balance equation puts all these copies in n. -/
lemma card_le_valuation {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) (T : Finset ℕ) (hT : T ⊆ n.primeFactors)
    (hd : ∀ q ∈ T, p ∣ 1 + q ^ n.factorization q) : T.card ≤ n.factorization p := by
  have hpow : p ^ T.card ∣ 2 * n := calc
    p ^ T.card = ∏ _q ∈ T, p := by simp
    _ ∣ ∏ q ∈ T, (1 + q ^ n.factorization q) := Finset.prod_dvd_prod_of_dvd _ _ hd
    _ ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hT
    _ = 2 * n := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hcop := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  exact (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
    ((hcop.pow_left T.card).dvd_of_dvd_mul_left hpow)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1.H2 := by
  rintro ⟨K, hK⟩ ⟨M, hM⟩
  refine ⟨max 1 M * K, fun n hn => ?_⟩
  let S := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / (1 + q)).minFac
  have hprime (q : ℕ) (hq : q ∈ S) : (f q).Prime ∧ f q ≠ 2 ∧ f q ∣ 1 + q ^ n.factorization q := by
    obtain ⟨hm, h2, he, ho⟩ := Finset.mem_filter.mp hq
    exact quotient_prime (Nat.prime_of_mem_primeFactors hm) h2 he ho
  have hcount : S.card ≤ max 1 M * (S.image f).card := by
    apply Finset.card_le_mul_card_image
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpr, hne, -⟩ := hprime a ha
    by_cases hrepeated : 2 ≤ n.factorization (f a)
    · exact (hM n hn (f a) hpr hne hrepeated).trans (le_max_right _ _)
    · have hone : n.factorization (f a) ≤ 1 := by omega
      apply le_trans (card_le_valuation hn hpr hne _ _ _) (hone.trans (le_max_left _ _))
      · exact (Finset.filter_subset _ S).trans (Finset.filter_subset _ _)
      · intro q hq
        obtain ⟨hm, heq⟩ := Finset.mem_filter.mp hq
        exact heq ▸ (hprime q hm).2.2
  apply le_trans (Finset.card_le_card (t := S) ?_) (hcount.trans (Nat.mul_le_mul_left _ (hK n hn)))
  intro q hq
  obtain ⟨hm, h2, he, ho, -⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hm, h2, he, ho⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2
