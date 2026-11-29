import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1

/-!
Finiteness from the two classes of 3-adic contributions.

The exact 3-adic balance bounds how many prime-power components contribute to
the exponent of 3. A bound on that exponent and a bound on the number of
noncontributing components give a bound on the total number of prime factors.
Fixed-cardinality finiteness then follows from the unitary abundancy product.
-/

namespace OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3

open scoped BigOperators

-- Fixed-cardinality product argument adapted from the merged R1 by adammcarter.
private lemma finite_product_fibers (k : ℕ) : ∀ r : ℝ,
    {T : Finset ℕ | T.card = k ∧ (∀ q ∈ T, 0 < q) ∧
      ∏ q ∈ T, (1 + (q : ℝ)⁻¹) = r}.Finite := by
  induction k with
  | zero =>
    intro r
    refine (Set.finite_singleton (∅ : Finset ℕ)).subset ?_
    rintro T ⟨hT, -, -⟩
    exact Set.mem_singleton_iff.mpr (Finset.card_eq_zero.mp hT)
  | succ k ih =>
    intro r
    by_cases hr : 1 < r
    · have hlim : Filter.Tendsto (fun m : ℕ => ((1 : ℝ) + (m : ℝ)⁻¹) ^ (k + 1))
          Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa using this.pow (k + 1)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hr))
      refine (Set.Finite.biUnion (Set.finite_lt_nat N) fun m _ =>
        (ih (r / (1 + (m : ℝ)⁻¹))).image (insert m)).subset ?_
      rintro T ⟨hcard, hpos, hprod⟩
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      let m := T.min' hne
      have hmT : m ∈ T := Finset.min'_mem T hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hfac : (0 : ℝ) < 1 + (m : ℝ)⁻¹ := by positivity
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      refine ⟨m, ?_, T.erase m, ⟨?_, ?_, ?_⟩, Finset.insert_erase hmT⟩
      · by_contra hlt
        have hle : r ≤ (1 + (m : ℝ)⁻¹) ^ (k + 1) := by
          rw [← hprod, ← hcard, ← Finset.prod_const]
          refine Finset.prod_le_prod (fun q hq => by positivity) (fun q hq => ?_)
          have : (m : ℝ) ≤ q := by exact_mod_cast Finset.min'_le T q hq
          linarith [inv_anti₀ hm0 this]
        exact (not_lt_of_ge hle) (hN m (by omega))
      · rw [Finset.card_erase_of_mem hmT, hcard]
        rfl
      · exact fun q hq => hpos q (Finset.mem_of_mem_erase hq)
      · rw [eq_div_iff hfac.ne', mul_comm, hsplit, hprod]
    · refine Set.Finite.subset (Set.finite_empty) ?_
      rintro T ⟨hcard, hpos, hprod⟩
      exfalso
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m, hmT⟩ := hne
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hpos m hmT
      have hsplit := Finset.mul_prod_erase T (fun q : ℕ => (1 + (q : ℝ)⁻¹)) hmT
      have htail : 1 ≤ ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) := by
        exact Finset.one_le_prod fun q _ => le_add_of_nonneg_right (by positivity)
      have hinv : (0 : ℝ) < (m : ℝ)⁻¹ := by positivity
      have hgt : 1 < (1 + (m : ℝ)⁻¹) * ∏ q ∈ T.erase m, (1 + (q : ℝ)⁻¹) :=
        lt_of_lt_of_le (by linarith) (le_mul_of_one_le_right (by positivity) htail)
      rw [hsplit, hprod] at hgt
      exact hr hgt

private lemma finite_at_fixed_card (k : ℕ) :
    {n : ℕ | n ≠ 0 ∧ n.primeFactors.card = k ∧
      ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2}.Finite := by
  refine ((finite_product_fibers k 2).image (fun T => ∏ q ∈ T, q)).subset ?_
  rintro n ⟨hn, hk, hprod⟩
  let q (p : ℕ) := p ^ n.factorization p
  have hexp : ∀ p ∈ n.primeFactors, n.factorization p ≠ 0 := fun p hp =>
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  have hinj : Set.InjOn q n.primeFactors := by
    intro p hp p' hp' heq
    change q p = q p' at heq
    have hpq : (q p).primeFactors = {p} :=
      Nat.primeFactors_prime_pow (hexp p hp) (Nat.prime_of_mem_primeFactors hp)
    rw [heq, Nat.primeFactors_prime_pow (hexp p' hp') (Nat.prime_of_mem_primeFactors hp')] at hpq
    exact Finset.singleton_inj.mp hpq.symm
  refine ⟨n.primeFactors.image q, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hk]
  · intro m hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  · rw [Finset.prod_image hinj]
    have hcast := congrArg (fun r : ℚ => (r : ℝ)) hprod
    dsimp only [q]
    push_cast at hcast ⊢
    exact hcast
  · change (∏ m ∈ n.primeFactors.image q, m) = n
    rw [Finset.prod_image hinj]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma count_positive_le_sum (s : Finset ℕ) (v : ℕ → ℕ) :
    (s.filter (fun p => ¬ v p = 0)).card ≤ ∑ p ∈ s, v p := by
  calc
    (s.filter (fun p => ¬ v p = 0)).card = ∑ _p ∈ s.filter (fun p => ¬ v p = 0), 1 := by simp
    _ ≤ ∑ p ∈ s.filter (fun p => ¬ v p = 0), v p := by
      apply Finset.sum_le_sum
      intro p hp
      have := (Finset.mem_filter.mp hp).2
      omega
    _ ≤ ∑ p ∈ s, v p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

-- Bound the total 3-adic contribution of the components other than the power of 3.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    1 ≤ padicValNat 2 n → 1 ≤ n.factorization 3 →
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 →
    padicValNat 2 n + 1 =
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    n.factorization 3 ≤ B

-- With a bounded 3-adic budget, bound the components that consume none of it.
def H2 : Prop :=
  ∀ B : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n →
    1 ≤ padicValNat 2 n → 1 ≤ n.factorization 3 → n.factorization 3 ≤ B →
    n.factorization 3 =
      (1 + 2 ^ padicValNat 2 n).factorization 3 +
        ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p).factorization 3 →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3 →
    padicValNat 2 n + 1 =
      (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + 1 →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (((n.primeFactors.erase 2).erase 3).filter
      (fun p => (1 + p ^ n.factorization p).factorization 3 = 0)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H2_R1.H3 := by
  intro h1 h2
  obtain ⟨B, hB⟩ := h1
  obtain ⟨K, hK⟩ := h2 B
  unfold OMA.R_Erdos1052_erdos_1052_R6_H2_R1.H3
  refine ((Set.finite_Iic (K + B + 2)).biUnion fun k _ => finite_at_fixed_card k).subset ?_
  rintro n ⟨hn, hd, ha, hb, hval3, hcap3, hval2, hwt2, hrat⟩
  have hbB := hB n hn hd ha hb hval3 hcap3 hval2 hwt2 hrat
  have hzero := hK n hn hd ha hb hbB hval3 hcap3 hval2 hwt2 hrat
  have hpositive := count_positive_le_sum ((n.primeFactors.erase 2).erase 3)
    (fun p => (1 + p ^ n.factorization p).factorization 3)
  have hpartition := ((n.primeFactors.erase 2).erase 3).card_filter_add_card_filter_not
    (fun p => (1 + p ^ n.factorization p).factorization 3 = 0)
  have hfact2 := Nat.factorization_def n Nat.prime_two
  have hm2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfact2]
    omega
  have hm3 : 3 ∈ n.primeFactors.erase 2 :=
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.2.ne'⟩⟩
  have hcard : n.primeFactors.card ≤ K + B + 2 := by
    rw [Finset.card_erase_of_mem hm3, Finset.card_erase_of_mem hm2] at hpartition
    omega
  have hfull :
      ∏ p ∈ n.primeFactors, ((1 : ℚ) + ((p : ℚ) ^ n.factorization p)⁻¹) = 2 := by
    rw [← Finset.mul_prod_erase _ _ hm2, ← Finset.mul_prod_erase _ _ hm3, hfact2, ← mul_assoc]
    exact hrat
  simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_ofPred_eq]
  exact ⟨n.primeFactors.card, hcard, hn.2.ne', rfl, hfull⟩

end OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R3
