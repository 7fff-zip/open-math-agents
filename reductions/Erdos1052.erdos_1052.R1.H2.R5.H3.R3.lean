import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5

/-!
Let the least odd prime factor of a unitary perfect number be p, with multiplicity e.
The unitary divisor product has at most e factors divisible by p. In the reverse
direction, fewer than e odd primes divide the factor belonging to p. A bound on e
and a bound at each e on the number of odd primes outside these two sets therefore
bound the total number of prime factors. The fixed-cardinality finiteness theorem
of Subbarao and Warren then gives the required bound on the exponent of two.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3

/-- Bound the multiplicity of the least odd prime when it is repeated. -/
def H1 : Prop :=
  ∃ E : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ n.factorization p → n.factorization p ≤ E

/-- For each fixed multiplicity, bound the number of odd primes outside both
divisibility relations with the least prime power. -/
def H2 : Prop :=
  ∀ e : ℕ, ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → 2 ≤ e → n.factorization p = e →
    ((n.primeFactors.erase 2).filter fun q =>
      ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e).card ≤ B

/-- Each component contributing to the multiplicity of p uses at least one copy of p. -/
lemma incoming_card {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (n.primeFactors.filter fun q => p ∣ 1 + q ^ n.factorization q).card ≤ n.factorization p := by
  let S := n.primeFactors.filter fun q => p ∣ 1 + q ^ n.factorization q
  have hd : p ^ S.card ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd (s := S) (fun _ => p) (fun q => 1 + q ^ n.factorization q)
      (fun q hq => (Finset.mem_filter.mp hq).2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have h := (hp.pow_dvd_iff_le_factorization (mul_ne_zero (by decide) hn.2.ne')).mp hd
  have hnd : ¬ p ∣ 2 := fun hdvd => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  simpa [Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne',
    Nat.factorization_eq_zero_of_not_dvd hnd] using h

/-- The odd primes dividing one plus the least prime power have product at most
half that number. Since each is at least p, there are strictly fewer than e. -/
lemma outgoing_card {n p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hmin : ∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) :
    ((n.primeFactors.erase 2).filter fun q => q ∣ 1 + p ^ e).card < e := by
  let T := (n.primeFactors.erase 2).filter fun q => q ∣ 1 + p ^ e
  have hprime (q) (hq : q ∈ T) := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
  have htwo : 2 ∣ 1 + p ^ e := by
    rw [add_comm, ← even_iff_two_dvd]
    exact ((hp.odd_of_ne_two hp2).pow).add_one
  have hd : (∏ q ∈ insert 2 T, q) ∣ 1 + p ^ e := by
    apply Finset.prod_primes_dvd
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact Nat.prime_two.prime
      · exact (hprime q hq).prime
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact htwo
      · exact (Finset.mem_filter.mp hq).2
  have hnot : 2 ∉ T := by simp [T]
  rw [Finset.prod_insert hnot] at hd
  have hlo : p ^ T.card ≤ ∏ q ∈ T, q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun q hq =>
      hmin q (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
        (Finset.ne_of_mem_erase (Finset.mem_filter.mp hq).1)
  have hhi := Nat.le_of_dvd (by omega : 0 < 1 + p ^ e) hd
  have hpow : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
  change T.card < e
  by_contra! h
  have := Nat.pow_le_pow_right hp.pos h
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H3 := by
  classical
  rintro ⟨E, hE⟩ h
  choose B hB using h
  let K := 1 + E + E + (Finset.range (E + 1)).sup B
  let F := ⋃ k ∈ Set.Iic K, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hF : F.Finite := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hF.image (padicValNat 2)).bddAbove
  refine ⟨A, fun n p hn hp hp2 hmin hrep => ?_⟩
  let e := n.factorization p
  let I := n.primeFactors.filter fun q => p ∣ 1 + q ^ n.factorization q
  let O := (n.primeFactors.erase 2).filter fun q => q ∣ 1 + p ^ e
  let R := (n.primeFactors.erase 2).filter fun q =>
    ¬ p ∣ 1 + q ^ n.factorization q ∧ ¬ q ∣ 1 + p ^ e
  have he : e ≤ E := hE n p hn hp hp2 hmin hrep
  have hi : I.card ≤ e := incoming_card hn (Nat.prime_of_mem_primeFactors hp) hp2
  have ho : O.card < e := outgoing_card (Nat.prime_of_mem_primeFactors hp) hp2
    (by dsimp [e]; omega) hmin
  have hr : R.card ≤ (Finset.range (E + 1)).sup B :=
    (hB e n p hn hp hp2 hmin hrep rfl).trans (Finset.le_sup (Finset.mem_range.mpr (by omega)))
  have cover : n.primeFactors ⊆ insert 2 ((I ∪ O) ∪ R) := by
    intro q hq
    by_cases htwo : q = 2
    · simp [htwo]
    · by_cases hin : p ∣ 1 + q ^ n.factorization q
      · simp [I, hq, hin]
      · by_cases hout : q ∣ 1 + p ^ e <;> simp [O, R, hq, htwo, hin, hout]
  have hk : n.primeFactors.card ≤ K := by
    have hcard := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
    have htotal := Finset.card_union_le (I ∪ O) R
    have hpairs := Finset.card_union_le I O
    dsimp only [K]
    omega
  exact hA ⟨n, Set.mem_biUnion (x := n.primeFactors.card) hk ⟨hn, rfl⟩, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R3
