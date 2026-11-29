import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1

/-! Every odd even-exponent component is reachable by divisibility edges from
the complementary components. Bounds on the initial vertices, the out-degrees,
and the distance from the initial vertices then give a uniform count. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3

open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq prod_ppow_eq)

/-- Every nonempty set of odd prime components has an incoming edge. Otherwise its
component product divides the product of its own sums, and coprimality also permits
extracting a factor of two for each component. The resulting divisor is too large. -/
private lemma incoming {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {T : Finset ℕ} (hT : T ⊆ n.primeFactors) (hodd : ∀ q ∈ T, q ≠ 2)
    (hne : T.Nonempty) :
    ∃ q ∈ T, ∃ p ∈ n.primeFactors \ T, q ∣ 1 + p ^ n.factorization p := by
  classical
  by_contra! h
  let x := fun p : ℕ => p ^ n.factorization p
  let f := fun p => 1 + x p
  let A := ∏ p ∈ T, x p
  let P := ∏ p ∈ T, f p
  let U := n.primeFactors \ T
  have hA : A ∣ n := by
    rw [← prod_ppow_eq hn.2.ne']
    exact Finset.prod_dvd_prod_of_subset T n.primeFactors x hT
  have hbalance : (∏ p ∈ U, f p) * P = 2 * n := by
    rw [Finset.prod_sdiff hT]
    exact balance_eq hn
  have hcoprime : Nat.Coprime A (∏ p ∈ U, f p) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact (Nat.prime_of_mem_primeFactors (hT hq)).coprime_iff_not_dvd.mpr (h q hq p hp)
  have hAP : A ∣ P :=
    hcoprime.dvd_of_dvd_mul_left (by rw [hbalance]; exact hA.trans (dvd_mul_left n 2))
  have htwo : 2 ^ T.card ∣ P := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd _ _
    intro q hq
    obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors (hT hq)).odd_of_ne_two
      (hodd q hq)).pow (n := n.factorization q)
    exact ⟨k + 1, by dsimp [f, x]; omega⟩
  have hcoprimeTwo : Nat.Coprime (2 ^ T.card) A := by
    apply Nat.Coprime.pow_left
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    exact ((Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors (hT hq))).mpr
      (hodd q hq).symm).pow_right (n.factorization q)
  have hlarge : 2 ^ T.card * A ∣ P := hcoprimeTwo.mul_dvd_of_dvd_of_dvd htwo hAP
  have hpos : 0 < P := Finset.prod_pos (fun q _ => by dsimp [f]; omega)
  have hlt : P < 2 ^ T.card * A := by
    have hpoint : ∀ q ∈ T, f q < 2 * x q := by
      intro q hq
      have hprime := Nat.prime_of_mem_primeFactors (hT hq)
      have hexp : n.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hT hq
      have hx : 1 < x q := one_lt_pow₀ hprime.one_lt hexp
      dsimp [f]
      omega
    dsimp [P, A]
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_lt_prod (fun p _ => by dsimp [f]; omega)
      (fun p hp => (hpoint p hp).le) ⟨q, hq, hpoint q hq⟩
  exact (not_lt_of_ge (Nat.le_of_dvd hpos hlarge)) hlt

private lemma eventually_reached {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : S ⊆ n.primeFactors) (hodd : ∀ q ∈ S, q ≠ 2) :
    let initial := S.filter (fun q => q ∣ ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p))
    let step := fun A : Finset ℕ =>
      A ∪ A.biUnion (fun p => S.filter (fun q => q ∣ 1 + p ^ n.factorization p))
    ∀ q ∈ S, ∃ k : ℕ, q ∈ (step^[k]) initial := by
  classical
  intro initial step q hq
  by_contra hqUnreached
  let T := S.filter (fun r => ¬ ∃ k : ℕ, r ∈ (step^[k]) initial)
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hT : T.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqUnreached⟩⟩
  obtain ⟨r, hr, p, hp, hdiv⟩ := incoming hn (hTS.trans hS) (fun r hr => hodd r (hTS hr)) hT
  have hrS := hTS hr
  refine (Finset.mem_filter.mp hr).2 ?_
  obtain ⟨hpPrime, hpT⟩ := Finset.mem_sdiff.mp hp
  by_cases hpS : p ∈ S
  · have hpReached : ∃ k : ℕ, p ∈ (step^[k]) initial := by
      by_contra h
      exact hpT (Finset.mem_filter.mpr ⟨hpS, h⟩)
    obtain ⟨k, hk⟩ := hpReached
    refine ⟨k + 1, ?_⟩
    rw [Function.iterate_succ_apply']
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p, hk, Finset.mem_filter.mpr ⟨hrS, hdiv⟩⟩)
  · refine ⟨0, Finset.mem_filter.mpr ⟨hrS, hdiv.trans ?_⟩⟩
    exact Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hpPrime, hpS⟩)

private lemma iterate_card_bound (S initial : Finset ℕ) (next : ℕ → Finset ℕ) (B C : ℕ)
    (hinitial : initial ⊆ S) (hB : initial.card ≤ B)
    (hnext : ∀ p ∈ S, next p ⊆ S) (hC : ∀ p ∈ S, (next p).card ≤ C) :
    ∀ k : ℕ, let A := ((fun A : Finset ℕ => A ∪ A.biUnion next)^[k]) initial
      A ⊆ S ∧ A.card ≤ B * (1 + C) ^ k := by
  intro k
  induction k with
  | zero => simpa using And.intro hinitial hB
  | succ k ih =>
    dsimp only at ih ⊢
    let A := ((fun A : Finset ℕ => A ∪ A.biUnion next)^[k]) initial
    have hsub : A ⊆ S := ih.1
    have hcard : A.card ≤ B * (1 + C) ^ k := ih.2
    rw [Function.iterate_succ_apply']
    change A ∪ A.biUnion next ⊆ S ∧ (A ∪ A.biUnion next).card ≤ _
    refine ⟨Finset.union_subset hsub ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, hqp⟩ := Finset.mem_biUnion.mp hq
      exact hnext p (hsub hp) hqp
    · have hsum : (∑ p ∈ A, (next p).card) ≤ A.card * C := by
        simpa using Finset.sum_le_sum (s := A) (fun p hp => hC p (hsub hp))
      calc
        (A ∪ A.biUnion next).card ≤ A.card + (A.biUnion next).card := Finset.card_union_le _ _
        _ ≤ A.card + A.card * C :=
          Nat.add_le_add_left (Finset.card_biUnion_le.trans hsum) _
        _ = A.card * (1 + C) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ (B * (1 + C) ^ k) * (1 + C) := Nat.mul_le_mul_right _ hcard
        _ = B * (1 + C) ^ (k + 1) := by rw [pow_succ, Nat.mul_assoc]

/-- Bound the number of odd even-exponent primes supplied directly by the complementary
prime powers. An edge from p to q means q divides one plus the component at p. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    (S.filter (fun q => q ∣ ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p))).card ≤ B

/-- Bound how many odd even-exponent primes a single component of the same class can supply. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    ∀ p ∈ S, (S.filter (fun q => q ∣ 1 + p ^ n.factorization p)).card ≤ C

/-- Bound the shortest distance from an externally supplied vertex to any vertex
reachable from it or from another externally supplied vertex. -/
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    let initial := S.filter (fun q => q ∣ ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p))
    let step := fun A : Finset ℕ =>
      A ∪ A.biUnion (fun p => S.filter (fun q => q ∣ 1 + p ^ n.factorization p))
    ∀ q : ℕ, (∃ k : ℕ, q ∈ (step^[k]) initial) → q ∈ (step^[D]) initial

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1.H1 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨B * (1 + C) ^ D, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
  let initial := S.filter (fun q => q ∣ ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p))
  let next := fun p => S.filter (fun q => q ∣ 1 + p ^ n.factorization p)
  let step := fun A : Finset ℕ => A ∪ A.biUnion next
  have hS : S ⊆ n.primeFactors := Finset.filter_subset _ _
  have hodd : ∀ q ∈ S, q ≠ 2 := fun q hq => (Finset.mem_filter.mp hq).2.1
  have hreach : S ⊆ (step^[D]) initial := fun q hq =>
    hD n hn q (eventually_reached hn S hS hodd q hq)
  have hcard : ((step^[D]) initial).card ≤ B * (1 + C) ^ D :=
    (iterate_card_bound S initial next B C (Finset.filter_subset _ _) (hB n hn)
      (fun _ _ => Finset.filter_subset _ _) (hC n hn) D).2
  refine (Finset.card_le_card (fun q hq => hreach ?_)).trans hcard
  obtain ⟨hq, hq2, _, he, _, _⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hq, hq2, he⟩

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3
