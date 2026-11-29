import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2

/-!
For the odd primes occurring exactly once, join p to q if q divides p + 1.
The balance equation makes the child sets disjoint and identifies the roots
as the primes supplied by components outside this set. Counting edges gives
an exact formula for the number of terminal primes.
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq)
open OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2 (unique_parent leaf_prime_factors)

/-- Bound the simple odd prime divisors supplied by the components outside S. -/
def H1 : Prop :=
  ∃ R : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    (S.filter fun q => q ∣ ∏ r ∈ n.primeFactors \ S, (1 + r ^ n.factorization r)).card ≤ R

/-- Bound the total number of simple odd divisors of the shifts beyond the
first distinct simple odd prime divisor at each shift. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ,
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    Erdos1052.IsUnitaryPerfect n →
    (∏ p ∈ S, (1 + (1 : ℚ) / (p : ℚ))) < 2 →
    (∑ p ∈ S, (1 : ℚ) / (p : ℚ)) < 1 →
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)).card ≤
      n.factorization 3 →
    (∑ p ∈ S, ((S.filter fun q => q ∣ p + 1).card - 1)) ≤ B

/-- Count edges by their endpoints. Each nonempty child set contributes one
edge plus its excess, and disjointness counts every child exactly once. -/
lemma count_ends (s : Finset ℕ) (c : ℕ → Finset ℕ)
    (hc : ∀ p ∈ s, c p ⊆ s) (hd : (s : Set ℕ).PairwiseDisjoint c) :
    (s.filter fun p => (c p).card = 0).card =
      (s \ s.biUnion c).card + ∑ p ∈ s, ((c p).card - 1) := by
  have hs : s.biUnion c ⊆ s := by
    intro q hq
    obtain ⟨p, hp, h⟩ := mem_biUnion.mp hq
    exact hc p hp h
  have he := card_sdiff_add_card_eq_card hs
  rw [card_biUnion hd] at he
  have hsplit := card_filter_add_card_filter_not (s := s) (p := fun p => (c p).card = 0)
  have hsum : (∑ p ∈ s, (c p).card) =
      (s.filter fun p => (c p).card ≠ 0).card + ∑ p ∈ s, ((c p).card - 1) := by
    calc
      _ = ∑ p ∈ s, ((if (c p).card ≠ 0 then 1 else 0) + ((c p).card - 1)) := by
        apply sum_congr rfl
        intro p _
        split_ifs <;> omega
      _ = _ := by rw [sum_add_distrib, sum_boole]; simp
  simp only [ne_eq] at hsum
  omega

/-- The terminal-prime count is exactly the sum of the two quantities. -/
theorem terminal_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    (S.filter (fun p => ∀ q ∈ (p + 1).primeFactors, q = 2 ∨ 2 ≤ n.factorization q)).card =
      (S.filter fun q => q ∣ ∏ r ∈ n.primeFactors \ S, (1 + r ^ n.factorization r)).card +
        ∑ p ∈ S, ((S.filter fun q => q ∣ p + 1).card - 1) := by
  classical
  intro S
  let c (p : ℕ) := S.filter fun q => q ∣ p + 1
  have hd : (S : Set ℕ).PairwiseDisjoint c := by
    intro p hp r hr hpr
    apply Finset.disjoint_left.mpr
    intro q hqp hqr
    obtain ⟨hq, hdiv⟩ := mem_filter.mp hqp
    obtain ⟨hp, _, ep⟩ := mem_filter.mp hp
    obtain ⟨hr, _, er⟩ := mem_filter.mp hr
    obtain ⟨hq, hq2, eqn⟩ := mem_filter.mp hq
    exact hpr (unique_parent hn hp hr ep er (Nat.prime_of_mem_primeFactors hq)
      hq2 eqn hdiv (mem_filter.mp hqr).2)
  have hleaf : (S.filter (fun p => ∀ q ∈ (p + 1).primeFactors, q = 2 ∨ 2 ≤ n.factorization q)) =
      S.filter fun p => (c p).card = 0 := by
    ext p
    simp only [mem_filter]
    refine and_congr_right fun hp => ⟨?_, ?_⟩
    · intro h
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hqs, hdiv⟩ := mem_filter.mp hq
      obtain ⟨hq, hq2, eqn⟩ := mem_filter.mp hqs
      have hfac := h q (Nat.mem_primeFactors.mpr
        ⟨Nat.prime_of_mem_primeFactors hq, hdiv, Nat.succ_ne_zero p⟩)
      omega
    · intro h
      obtain ⟨hp, hp2, ep⟩ := mem_filter.mp hp
      apply leaf_prime_factors hn hp hp2 ep
      intro q hq hrel
      have hm : q ∈ c p := mem_filter.mpr ⟨hq, hrel.2⟩
      simp [card_eq_zero.mp h] at hm
  let f (r : ℕ) := 1 + r ^ n.factorization r
  let outside := ∏ r ∈ n.primeFactors \ S, f r
  let inside := ∏ r ∈ S, f r
  have hb : outside * inside = 2 * n :=
    (Finset.prod_sdiff (f := f) (show S ⊆ n.primeFactors from filter_subset _ _)).trans
      (balance_eq hn)
  have hroots : S \ S.biUnion c = S.filter fun q => q ∣ outside := by
    ext q
    simp only [mem_sdiff, mem_filter]
    refine and_congr_right fun hq => ?_
    obtain ⟨hqn, hq2, eqn⟩ := mem_filter.mp hq
    have prime := Nat.prime_of_mem_primeFactors hqn
    have hi : q ∈ S.biUnion c ↔ q ∣ inside := by
      rw [show inside = ∏ r ∈ S, f r from rfl, Prime.dvd_finsetProd_iff prime.prime]
      simp only [mem_biUnion]
      constructor
      · rintro ⟨r, hr, hc⟩
        refine ⟨r, hr, ?_⟩
        simpa [f, (mem_filter.mp hr).2.2, Nat.add_comm] using (mem_filter.mp hc).2
      · rintro ⟨r, hr, h⟩
        refine ⟨r, hr, mem_filter.mpr ⟨hq, ?_⟩⟩
        simpa [f, (mem_filter.mp hr).2.2, Nat.add_comm] using h
    rw [hi]
    constructor
    · intro h
      have htotal : q ∣ outside * inside := hb ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqn) 2
      exact (prime.dvd_mul.mp htotal).resolve_right h
    · intro ho hi
      have hsq : q ^ 2 ∣ 2 * n := by
        rw [pow_two, ← hb]
        exact Nat.mul_dvd_mul ho hi
      have hv := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 prime.ne_zero)
        (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr hsq q
      rw [prime.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, eqn] at hv
      omega
  rw [hleaf, count_ends S c (fun _ _ => filter_subset _ _) hd, hroots]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2.H1 := by
  rintro ⟨R, hR⟩ ⟨B, hB⟩
  refine ⟨R + B, ?_⟩
  intro n S hn hprod hsum hmod
  exact (terminal_count hn).le.trans
    (Nat.add_le_add (hR n hn hprod hsum hmod) (hB n hn hprod hsum hmod))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H1_R1
