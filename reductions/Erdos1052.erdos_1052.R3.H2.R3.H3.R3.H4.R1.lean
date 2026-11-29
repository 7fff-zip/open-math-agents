import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3

/-!
Let a be the exponent of 2 in an even unitary perfect number. Keep the odd
prime powers up to (a+1)². There are at most a+1 odd components in total,
so removing the larger ones reduces the abundancy product by at most 2/(a+1).
Removing the power of 2 costs at most another 2/(a+1). Thus the retained
product approaches 2 from below if a grows without bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1

-- Count only the odd components up to the square of the available 2-adic budget.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    ((n.primeFactors.erase 2).filter
      (fun p => p ^ n.factorization p ≤ (n.factorization 2 + 1) ^ 2)).card ≤ B

-- Products of bounded length have a uniform gap below 2. One can prove this
-- by sorting the denominators and passing to a subsequence on which each is
-- constant or tends to infinity. The constant factors cannot multiply to 2,
-- since the omitted factors are all at least 1.
def H2 : Prop :=
  ∀ B : ℕ, ∃ D : ℕ, ∀ (s : Finset ℕ) (q : ℕ → ℕ), s.card ≤ B →
    (∀ i ∈ s, 0 < q i) →
    (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) < 2 →
    (∏ i ∈ s, (1 + ((q i : ℚ))⁻¹)) + 1 / (D + 1 : ℚ) ≤ 2

lemma odd_count {n : ℕ} (hn : 0 < n)
    (he : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (h2 : 2 ∈ n.primeFactors) :
    (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1 := by
  have hv := congrArg (fun m : ℕ => m.factorization 2) he
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self, ← Finset.add_sum_erase _ _ h2] at hv
  have hc : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by
    calc
      _ = ∑ _p ∈ n.primeFactors.erase 2, 1 := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp
        obtain ⟨t, ht⟩ := ((Nat.prime_of_mem_primeFactors hmem).odd_of_ne_two hne).pow
          (n := n.factorization p)
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp ⟨t + 1, by omega⟩
  omega

lemma abundancy_eq {n : ℕ} (hn : 0 < n)
    (he : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)⁻¹) = 2 := by
  have hpow := Nat.prod_factorization_pow_eq_self hn.ne'
  rw [Finsupp.prod, Nat.support_factorization] at hpow
  have hden : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ)) = n := by
    exact_mod_cast hpow
  have hnum : (∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ))) =
      2 * n := by exact_mod_cast he
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, (1 + ((p ^ n.factorization p : ℕ) : ℚ)) /
          ((p ^ n.factorization p : ℕ) : ℚ) := by
        apply Finset.prod_congr rfl
        intro p hp
        have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
        have hq : ((p ^ n.factorization p : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
        ring
    _ = _ := by rw [Finset.prod_div_distrib, hnum, hden]; field_simp

-- Deleting one factor of size at most 1+c costs at most 2c, since
-- every partial product, including the base u, is at most 2.
lemma tail_loss (s : Finset ℕ) (f : ℕ → ℚ) (u c : ℚ) (hu : 0 ≤ u)
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i ≤ c)
    (ht : u * ∏ i ∈ s, (1 + f i) ≤ 2) :
    u * ∏ i ∈ s, (1 + f i) - u ≤ (s.card : ℚ) * 2 * c := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ← mul_left_comm] at ht ⊢
    have hfi := hf i (Finset.mem_insert_self i s)
    have hfs := fun j (hj : j ∈ s) => hf j (Finset.mem_insert_of_mem hj)
    have hnon : 0 ≤ u * ∏ j ∈ s, (1 + f j) :=
      mul_nonneg hu (Finset.prod_nonneg fun j hj => by linarith [(hfs j hj).1])
    have hsmall : u * ∏ j ∈ s, (1 + f j) ≤ 2 := by nlinarith [mul_nonneg hfi.1 hnon]
    have hind := ih hfs hsmall
    have hinc := mul_le_mul hfi.2 hsmall hnon (hfi.1.trans hfi.2)
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [hind, hinc]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3.H4 := by
  rintro ⟨B, hB⟩ hgap
  obtain ⟨D, hD⟩ := hgap B
  refine ⟨4 * (D + 1), ?_⟩
  intro n hn he
  dsimp only
  intro ha _ _ _
  let a := n.factorization 2
  let q := fun p : ℕ => p ^ n.factorization p
  let odd := n.primeFactors.erase 2
  let small := odd.filter (fun p => q p ≤ (a + 1) ^ 2)
  let large := odd.filter (fun p => ¬ q p ≤ (a + 1) ^ 2)
  let f := fun p => ((q p : ℚ))⁻¹
  let u := ∏ p ∈ small, (1 + f p)
  let v := u * ∏ p ∈ large, (1 + f p)
  let t : ℚ := a + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hparts : v = ∏ p ∈ odd, (1 + f p) :=
    Finset.prod_filter_mul_prod_filter_not _ _ _
  have hprod : (1 + f 2) * v = 2 := by
    rw [hparts]
    exact (Finset.mul_prod_erase _ (fun p => 1 + f p) h2).trans (abundancy_eq hn he)
  have hf0 (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have hu : 1 ≤ u := Finset.one_le_prod fun p _ => by linarith [hf0 p]
  have huv : u ≤ v := le_mul_of_one_le_right (by linarith)
    (Finset.one_le_prod fun p _ => by linarith [hf0 p])
  have hf2 : 0 < f 2 := by dsimp [f, q]; positivity
  have hvpos : 0 < v := by linarith
  have hv : v < 2 := by nlinarith [mul_pos hf2 hvpos]
  have hsmall := hD small q (hB n hn he) (by
    intro p hp
    have hm := (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2
    exact pow_pos (Nat.prime_of_mem_primeFactors hm).pos _) (huv.trans_lt hv)
  change u + 1 / (D + 1 : ℚ) ≤ 2 at hsmall
  have hcard : (large.card : ℚ) ≤ t := by
    have hnat : large.card ≤ a + 1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (odd_count hn he h2)
    dsimp only [t]
    exact_mod_cast hnat
  have hloss := tail_loss large f u (1 / t ^ 2) (by linarith) (by
    intro p hp
    have hb : (a + 1) ^ 2 < q p := lt_of_not_ge (Finset.mem_filter.mp hp).2
    have hq : t ^ 2 ≤ (q p : ℚ) := by dsimp only [t]; exact_mod_cast hb.le
    exact ⟨hf0 p, by simpa [f, one_div] using inv_anti₀ (sq_pos_of_pos ht) hq⟩) hv.le
  change v - u ≤ (large.card : ℚ) * 2 * (1 / t ^ 2) at hloss
  have htail : v - u ≤ 2 / t := calc
    _ ≤ (large.card : ℚ) * 2 * (1 / t ^ 2) := hloss
    _ ≤ t * 2 * (1 / t ^ 2) := by gcongr
    _ = _ := by field_simp
  have hexp : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have hpow : t ≤ (q 2 : ℚ) := by dsimp only [t, q]; exact_mod_cast hexp
  have hrec : f 2 ≤ 1 / t := by simpa [f, one_div] using inv_anti₀ ht hpow
  have htwo : 2 - v ≤ 2 / t := by
    have hmul := mul_le_mul hrec hv.le hvpos.le (by positivity : 0 ≤ 1 / t)
    simp only [div_eq_mul_inv, one_mul] at hmul ⊢
    linarith only [hmul, hprod]
  have hgap' : 1 / (D + 1 : ℚ) ≤ 4 / t := by
    simp only [div_eq_mul_inv] at hsmall htail htwo ⊢
    linarith only [hsmall, htail, htwo]
  have hd : (0 : ℚ) < D + 1 := by positivity
  have hfinal := (div_le_div_iff₀ hd ht).mp hgap'
  change a ≤ 4 * (D + 1)
  have hnat : a + 1 ≤ 4 * (D + 1) := by exact_mod_cast (by simpa [t] using hfinal : (a : ℚ) + 1 ≤ 4 * (D + 1))
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R3_H4_R1
