import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1

/-!
Draw an edge from a prime divisor p of n to each prime divisor of n dividing
the component sum at p. For a unitary perfect number every nonempty proper
subset of the primes has an outgoing edge. Otherwise the complementary
prime-power product divides its own unitary sum, forcing the abundancy of
that complement to be at least two. The factors in the subset then make the
abundancy of n strictly larger than two.

For numbers with a shared odd prime divisor of two component sums, the
remaining questions concern the number of outgoing neighbors of a vertex
and the number of rounds of expansion from two. Together these control the
total number of primes, to which fixed-cardinality finiteness applies.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1

/-- Uniform bound for the number of prime neighbors of one component. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (padicValNat 2 n).Coprime (2 ^ padicValNat 2 n + 1) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      2 ≤ (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card) →
    ∀ p ∈ n.primeFactors,
      (n.primeFactors.filter (fun t => t ∣ 1 + p ^ n.factorization p)).card ≤ B

/-- Uniform bound for the round at which expansion from two stops adding primes. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 2 ∣ n →
    (padicValNat 2 n).Coprime (2 ^ padicValNat 2 n + 1) →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      2 ≤ (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card) →
    let expand := fun S : Finset ℕ =>
      S ∪ S.biUnion (fun p => n.primeFactors.filter (fun t => t ∣ 1 + p ^ n.factorization p))
    expand^[D + 1] {2} = expand^[D] {2}

/-- A closed, nonempty set of components is the whole prime support. -/
theorem closed_support {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (hne : S.Nonempty)
    (closed : ∀ p ∈ S, ∀ t ∈ n.primeFactors, t ∣ 1 + p ^ n.factorization p → t ∈ S) :
    S = n.primeFactors := by
  apply Subset.antisymm hS
  intro t ht
  by_contra hmiss
  let T := n.primeFactors \ S
  let c := fun p : ℕ => p ^ n.factorization p
  let m := fun U : Finset ℕ => ∏ p ∈ U, c p
  let u := fun U : Finset ℕ => ∏ p ∈ U, (1 + c p)
  have hT : T ⊆ n.primeFactors := sdiff_subset
  have hlt (U : Finset ℕ) (hU : U ⊆ n.primeFactors) (h : U.Nonempty) : m U < u U :=
    prod_lt_prod_of_nonempty
      (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hU hp)).pos _)
      (fun p _ => by change c p < 1 + c p; omega) h
  have hbal : u T * u S = 2 * (m T * m S) := by
    dsimp only [u, m, T, c]
    rw [prod_sdiff hS, prod_sdiff hS, prod_eq_two_mul hn, prod_primeFactors_pow_self hn.2.ne']
  have hcop : (m T).Coprime (u S) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    apply (Nat.prime_of_mem_primeFactors (hT hp)).coprime_iff_not_dvd.mpr
    exact fun hd => (mem_sdiff.mp hp).2 (closed r hr p (hT hp) hd)
  have hd : m T ∣ u T * u S := by rw [hbal]; exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  obtain ⟨k, hk⟩ := hcop.dvd_of_dvd_mul_right hd
  have hlarge := hlt T hT ⟨t, mem_sdiff.mpr ⟨ht, hmiss⟩⟩
  have hk2 : 2 ≤ k := by
    by_contra! hsmall
    interval_cases k <;> simp_all
  have hdouble : 2 * m T ≤ u T := by
    rw [hk, mul_comm]
    exact Nat.mul_le_mul_left _ hk2
  have hpos : 0 < m T := by
    exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _
  have hbound := Nat.mul_le_mul_right (u S) hdouble
  have hstrict := Nat.mul_lt_mul_of_pos_left (hlt S hS hne) (show 0 < 2 * m T by omega)
  rw [hbal] at hbound
  nlinarith only [hstrict, hbound]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1.H3 := by
  classical
  rintro ⟨B, branch⟩ ⟨D, depth⟩
  let K := (B + 1) ^ D
  have finite := (Set.finite_Iic K).biUnion fun k _ => finite_card_primeFactors k
  obtain ⟨A, upper⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hc q hq hq2 r hr s hs hrs hg
  by_cases htwo : 2 ∣ n
  swap
  · simp [padicValNat.eq_zero_of_not_dvd htwo]
  have collision : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧
      2 ≤ (n.primeFactors.filter (fun r => q ∣ 1 + r ^ n.factorization r)).card := by
    refine ⟨q, hq, hq2, ?_⟩
    exact Finset.one_lt_card.mpr ⟨r, mem_filter.mpr ⟨hr, hg.trans (Nat.gcd_dvd_left _ _)⟩,
      s, mem_filter.mpr ⟨hs, hg.trans (Nat.gcd_dvd_right _ _)⟩, hrs⟩
  let kids := fun p : ℕ => n.primeFactors.filter (fun t => t ∣ 1 + p ^ n.factorization p)
  let expand := fun S : Finset ℕ => S ∪ S.biUnion kids
  let layer := fun i : ℕ => expand^[i] {2}
  have step (i : ℕ) : layer (i+1) = expand (layer i) :=
    Function.iterate_succ_apply' _ _ _
  have start : layer 0 = {2} := rfl
  have support (i : ℕ) : layer i ⊆ n.primeFactors := by
    induction i with
    | zero => simpa [start] using Nat.mem_primeFactors.mpr ⟨Nat.prime_two, htwo, hn.2.ne'⟩
    | succ i ih =>
      rw [step]
      apply union_subset ih
      intro t ht
      obtain ⟨p, _, hm⟩ := mem_biUnion.mp ht
      exact (mem_filter.mp hm).1
  have size (i : ℕ) : (layer i).card ≤ (B+1)^i := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      rw [step, pow_succ]
      calc
        (expand (layer i)).card ≤ (layer i).card + ((layer i).biUnion kids).card :=
          card_union_le _ _
        _ ≤ (layer i).card + (layer i).card * B := by
          exact Nat.add_le_add_left (card_biUnion_le_card_mul _ _ _ fun p hp =>
            branch n hn hc collision p (support i hp)) _
        _ = (layer i).card * (B + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ ih
  have two_mem (i : ℕ) : 2 ∈ layer i := by
    induction i with
    | zero => simp [start]
    | succ i ih => rw [step]; exact mem_union_left _ ih
  have halt : expand (layer D) = layer D := (step D).symm.trans (depth n hn htwo hc collision)
  have full := closed_support hn (support D) ⟨2, two_mem D⟩ (by
    intro p hp t ht hd
    rw [← halt]
    exact mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨ht, hd⟩⟩))
  apply upper
  refine ⟨n, Set.mem_biUnion (x := n.primeFactors.card) ?_ ⟨hn, rfl⟩, rfl⟩
  exact Set.mem_Iic.mpr (full ▸ size D)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R6_H2_R1_H3_R1
