import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5

/-!
In the unitary divisor product for n, exactly one component sum is divisible by the least
odd prime p when p divides n only once. Its base is two precisely when the exponent of two
is odd. We reduce to bounding the number of distinct prime factors in the two resulting
cases, using finiteness of unitary perfect numbers with fixed prime-factor count.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1

/-- When the power of two supplies the bottom prime, that prime is three.
The exponent of two is coprime to six and none of the odd components supplies three. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    Odd (n.factorization 2) → ¬ 3 ∣ n.factorization 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r) →
    n.primeFactors.card ≤ K

/-- With even exponent of two, a unique larger odd prime q supplies p.
Its exponent is odd, and its component sum contains exactly one factor of p. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n p c q : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → n.factorization p = 1 → p + 1 = 2 ^ c →
    Even (n.factorization 2) → q ∈ n.primeFactors → p < q → Odd (n.factorization q) →
    (1 + q ^ n.factorization q).factorization p = 1 →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    n.primeFactors.card ≤ K

/-- Take the p-adic valuation of the unitary divisor product. Its terms sum to one. -/
lemma unique_factor {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (he : n.factorization p = 1) :
    ∃ q ∈ n.primeFactors, p ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization p = 1 ∧
      ∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r := by
  let f := fun r : ℕ => 1 + r ^ n.factorization r
  have hf (r : ℕ) : f r ≠ 0 := by dsimp [f]; omega
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hprod : ∏ r ∈ n.primeFactors, f r = 2 * n := prod_eq_two_mul hn
  have hsum : ∑ r ∈ n.primeFactors, (f r).factorization p = 1 := by
    rw [← Nat.factorization_prod_apply (fun r _ => hf r), hprod,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply, he]
    simp [Ne.symm hp2]
  have hdiv : p ∣ ∏ r ∈ n.primeFactors, f r := by
    rw [hprod]
    exact (Nat.dvd_of_mem_primeFactors hp).mul_left _
  obtain ⟨q, hq, hd⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hdiv
  have hpos := hprime.factorization_pos_of_dvd (hf q) hd
  have hsplit := Finset.sum_erase_add n.primeFactors (fun r => (f r).factorization p) hq
  rw [hsum] at hsplit
  have hv : (f q).factorization p = 1 := by omega
  refine ⟨q, hq, hd, hv, ?_⟩
  intro r hr hrq hrdiv
  have hle := Finset.single_le_sum (fun i _ => Nat.zero_le ((f i).factorization p))
    (Finset.mem_erase.mpr ⟨hrq, hr⟩)
  have := hprime.factorization_pos_of_dvd (hf r) hrdiv
  omega

/-- A Mersenne prime is three modulo four, so minus one cannot be an even power modulo p. -/
lemma odd_supplier_exponent {p c q e : ℕ} (hp : p.Prime) (hc : p + 1 = 2 ^ c)
    (hd : p ∣ 1 + q ^ e) : Odd e := by
  have hc2 : 2 ≤ c := by
    by_contra! h
    interval_cases c <;> simp_all
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hc2
  rw [pow_add] at hc
  have hp4 : p % 4 = 3 := by norm_num at hc; omega
  let : Fact p.Prime := ⟨hp⟩
  by_contra h
  obtain ⟨j, rfl⟩ := Nat.not_odd_iff_even.mp h
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rw [pow_add] at hz
  apply ZMod.exists_sq_eq_neg_one_iff.mp _ hp4
  exact ⟨(q : ZMod p) ^ j, by linear_combination -hz⟩

/-- An odd exponent at two forces three into the odd support, hence to its bottom. -/
lemma three_at_bottom {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2)
    (hmin : ∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) (ha : Odd (n.factorization 2)) :
    p = 3 ∧ 2 ∈ n.primeFactors ∧ 3 ∣ 1 + 2 ^ n.factorization 2 := by
  have ha0 : n.factorization 2 ≠ 0 := by rintro h; simp [h] at ha
  have htwo : 2 ∈ n.primeFactors := Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr ha0
  have hd : 3 ∣ 1 + 2 ^ n.factorization 2 := by
    simpa using ha.nat_add_dvd_pow_add_pow 1 2
  have hprod := hd.trans (Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) htwo)
  rw [prod_eq_two_mul hn] at hprod
  have h3n := (Nat.prime_three.dvd_mul.mp hprod).resolve_left (by decide)
  have hle := hmin 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn.2.ne'⟩) (by decide)
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  exact ⟨by omega, htwo, hd⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H2 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  have hfin := (Set.finite_Iic (max K₁ K₂)).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hfin.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n p c hn hsq hp hp2 hmin he hc => ?_⟩
  apply hA
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn, rfl⟩, rfl⟩
  obtain ⟨q, hq, hd, hv, hu⟩ := unique_factor hn hp hp2 he
  have hodd := odd_supplier_exponent (Nat.prime_of_mem_primeFactors hp) hc hd
  by_cases hq2 : q = 2
  · subst q
    obtain ⟨rfl, -, -⟩ := three_at_bottom hn hp hp2 hmin hodd
    have hnot : ¬ 3 ∣ n.factorization 2 := by
      rintro ⟨j, hj⟩
      rw [hj] at hodd
      have hjodd : Odd j := (Nat.odd_mul.mp hodd).2
      have h9 : 3 ^ 2 ∣ 1 + 2 ^ n.factorization 2 := by
        rw [hj, pow_mul]
        simpa using hjodd.nat_add_dvd_pow_add_pow 1 8
      have := (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp h9
      omega
    exact (h₁ n hn hsq he hodd hnot hu).trans (le_max_left _ _)
  · have haq : Even (n.factorization 2) := by
      apply Nat.not_odd_iff_even.mp
      intro ha
      obtain ⟨rfl, ht, h3⟩ := three_at_bottom hn hp hp2 hmin ha
      exact hu 2 ht (Ne.symm hq2) h3
    have hne : q ≠ p := by
      rintro rfl
      rw [he, pow_one] at hd
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (by simpa using hd)
    exact (h₂ n p c q hn hsq hp hp2 hmin he hc haq hq
      (lt_of_le_of_ne (hmin q hq hq2) (Ne.symm hne)) hodd hv hu).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1
