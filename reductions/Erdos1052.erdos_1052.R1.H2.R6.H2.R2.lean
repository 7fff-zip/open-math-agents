import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6

/-! Every odd prime can be traced back through linear component sums to a
source at two or a repeated prime. Bounds on the number of sources and on
the size of each descendant set then bound the total prime support. -/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R2

/-- Count the distinct odd primes supplied by the component at two or by a
repeated prime power. Many different components can supply the same prime. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ ∃ r ∈ n.primeFactors,
      (r = 2 ∨ n.factorization r ≠ 1) ∧ q ∣ 1 + r ^ n.factorization r)).card ≤ B

/-- Bound the number of descendants of any single odd prime. Each link
follows an odd prime divisor of p+1 from a prime occurring just once. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Nat.Coprime (padicValNat 2 n) (2 ^ padicValNat 2 n + 1) →
    ∀ r ∈ n.primeFactors, r ≠ 2 →
    Set.ncard {q ∈ n.primeFactors | Relation.ReflTransGen
      (fun p s : ℕ => n.factorization p = 1 ∧ s.Prime ∧ s ≠ 2 ∧ s ∣ 1 + p) r q} ≤ C

lemma reaches_from_component {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (q : ℕ) (hq : q ∈ n.primeFactors) (hq2 : q ≠ 2) :
    ∃ r ∈ n.primeFactors, (r ≠ 2 ∧ ∃ p ∈ n.primeFactors,
      (p = 2 ∨ n.factorization p ≠ 1) ∧ r ∣ 1 + p ^ n.factorization p) ∧
      Relation.ReflTransGen
        (fun p s : ℕ => n.factorization p = 1 ∧ s.Prime ∧ s ≠ 2 ∧ s ∣ 1 + p) r q := by
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hd := (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left n 2)
  rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hd
  obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hd
  by_cases hex : p = 2 ∨ n.factorization p ≠ 1
  · exact ⟨q, hq, ⟨hq2, p, hp, hex, hd⟩, .refl⟩
  push Not at hex
  rw [hex.2, pow_one] at hd
  have hlt : q < p := by
    have hle := Nat.le_of_dvd (by omega : 0 < 1 + p) hd
    have hodd := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hex.1
    have hoddq := hprime.odd_of_ne_two hq2
    obtain ⟨i, hi⟩ := hodd
    obtain ⟨j, hj⟩ := hoddq
    have hneq : q ≠ p := by
      rintro rfl
      exact hprime.not_dvd_one (by simpa using (Nat.dvd_sub hd (dvd_refl q)))
    omega
  obtain ⟨r, hr, hroot, hpath⟩ := reaches_from_component hn p hp hex.1
  exact ⟨r, hr, hroot, hpath.tail ⟨hex.2, hprime, hq2, hd⟩⟩
termination_by n - q
decreasing_by
  have := Nat.le_of_dvd hn.2 (Nat.dvd_of_mem_primeFactors hp)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6.H2 := by
  classical
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  let K := B * C + 1
  have hf := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hf.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n hn hsq hcop => hA ⟨n, ?_, rfl⟩⟩
  refine Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr ?_) ⟨hn, rfl⟩
  let roots := n.primeFactors.filter (fun q => q ≠ 2 ∧ ∃ r ∈ n.primeFactors,
    (r = 2 ∨ n.factorization r ≠ 1) ∧ q ∣ 1 + r ^ n.factorization r)
  let reach (r : ℕ) := n.primeFactors.filter (fun q => Relation.ReflTransGen
    (fun p s : ℕ => n.factorization p = 1 ∧ s.Prime ∧ s ≠ 2 ∧ s ∣ 1 + p) r q)
  have hc (r : ℕ) (hr : r ∈ roots) : (reach r).card ≤ C := by
    obtain ⟨hp, h2, _⟩ := Finset.mem_filter.mp hr
    simpa [reach, ← Set.ncard_coe_finset, Finset.coe_filter] using hC n hn hsq hcop r hp h2
  have cover : n.primeFactors ⊆ insert 2 (roots.biUnion reach) := by
    intro q hq
    by_cases h2 : q = 2
    · simp [h2]
    obtain ⟨r, hr, hs, ht⟩ := reaches_from_component hn q hq h2
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_filter.mpr ⟨hr, hs⟩, Finset.mem_filter.mpr ⟨hq, ht⟩⟩)
  have htotal : (roots.biUnion reach).card ≤ B * C := calc
    _ ≤ ∑ r ∈ roots, (reach r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ roots, C := Finset.sum_le_sum hc
    _ = roots.card * C := by simp
    _ ≤ _ := Nat.mul_le_mul_right C (hB n hn hsq hcop)
  exact (Finset.card_le_card cover).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right htotal 1))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R2
