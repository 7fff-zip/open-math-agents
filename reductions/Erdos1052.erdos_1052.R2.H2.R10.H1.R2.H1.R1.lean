import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2

/-! Count the residual primes by the factors that supply them. At most four
primes in the support are outside the class one modulo three. Above an
arbitrary cutoff, a shift with at most one remaining divisor can account
for at most one prime, and a Mersenne shift accounts for none. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R1

/-- Bound the number of seed prime divisors congruent to one modulo three. -/
def H1 : Prop :=
  ∃ S : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    (5 ≤ a) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ((2^a+1).primeFactors.filter fun r => r % 3 = 1).card ≤ S

/-- Bound the number of shifts in residue class one with multiple large divisors in that class. -/
def H2 : Prop :=
  ∃ K B : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    (5 ≤ a) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter fun p => p % 3 = 1 ∧
      2 ≤ (P.filter fun r => K < r ∧ r % 3 = 1 ∧ r ∣ p+1).card).card ≤ B

/-- Bound the number of distinct prime divisors congruent to one modulo three in a single shift. -/
def H3 : Prop :=
  ∃ W : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    (5 ≤ a) →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ p ∈ P, ((p+1).primeFactors.filter fun r => r % 3 = 1).card ≤ W

private lemma three_budget {P : Finset ℕ} {a : ℕ}
    (hp : ∀ q ∈ P, q.Prime ∧ q ≠ 3)
    (E : (2^a+1)*(∏ q ∈ P, ordCompl[2] (q+1)) = 1565001 * ∏ q ∈ P, q) :
    (P.filter fun q => q % 3 ≠ 1).card ≤ 4 := by
  let T := P.filter fun q => q % 3 ≠ 1
  have nd (q : ℕ) (hq : q ∈ P) : ¬3 ∣ q := fun h =>
    (hp q hq).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hp q hq).1).mp h).symm
  have each (q : ℕ) (h : q ∈ T) : 3 ∣ ordCompl[2] (q+1) := by
    obtain ⟨hq,hr⟩ := Finset.mem_filter.mp h
    have := nd q hq
    exact Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 3 ∣ q+1) (by decide : ¬2 ∣ 3)
  have div : 3^T.card ∣ ∏ q ∈ T, ordCompl[2] (q+1) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ each
  have d : 3^T.card ∣ 1565001 * ∏ q ∈ P, q := by
    rw [← E]
    exact dvd_mul_of_dvd_right (div.trans (Finset.prod_dvd_prod_of_subset T P
      (fun q => ordCompl[2] (q+1)) (Finset.filter_subset _ _))) _
  have cop : Nat.Coprime 3 (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr
    (fun q hq => Nat.prime_three.coprime_iff_not_dvd.mpr (nd q hq))
  have cap := (Nat.prime_three.pow_dvd_iff_le_factorization (by decide : 1565001 ≠ 0)).mp
    ((cop.pow_left T.card).dvd_of_dvd_mul_right d)
  have val : (1565001 : ℕ).factorization 3 = 4 := by
    change (3^4 * 139^2 : ℕ).factorization 3 = 4
    rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_three,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3 ∣ 139^2)]
  exact cap.trans val.le

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2.H1 := by
  rintro ⟨S, seed⟩ ⟨K, B, branches⟩ ⟨W, width⟩
  refine ⟨K+1+4+S+(B+4)*W, ?_⟩
  intro a P ha hp E
  let A := P.filter fun q => q % 3 ≠ 1
  let F := fun p : ℕ => P.filter fun r => K < r ∧ r % 3 = 1 ∧ r ∣ p+1
  let D := P.filter fun p => 2 ≤ (F p).card
  let U := P.filter fun p => ordCompl[2] (p+1) ≠ 1
  let Z := (2^a+1).primeFactors.filter fun r => r % 3 = 1
  have good {p} (h : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    have ⟨pp,out⟩ := hp p h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at out
    exact ⟨pp,out.1,out.2.1⟩
  have oddEq := Core3139Seed.residual_odd (by omega : 0 < a)
    (fun q h => ⟨(good h).1,(good h).2.1⟩) E
  have budget : A.card ≤ 4 := three_budget (fun q h => ⟨(good h).1,(good h).2.2⟩) oddEq
  have dcard : D.card ≤ B+4 := by
    have cover : D ⊆ (P.filter fun p => p % 3 = 1 ∧ 2 ≤ (F p).card) ∪ A := by
      intro p h
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp h
      by_cases hr : p % 3 = 1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,hr,hc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,hr⟩)
    exact ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add (branches a P ha hp E) budget)
  have multi : (D.biUnion F).card ≤ (B+4)*W := by
    apply (Finset.card_biUnion_le_card_mul D F W ?_).trans (Nat.mul_le_mul_right _ dcard)
    intro p h
    apply (Finset.card_le_card ?_).trans (width a P ha hp E p (Finset.mem_filter.mp h).1)
    intro r hr
    obtain ⟨hm,_,hc,hd⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(good hm).1,hd,by omega⟩,hc⟩
  have unary : ((U \ D).biUnion F).card ≤ U.card := by
    apply (Finset.card_biUnion_le_card_mul (U \ D) F 1 ?_).trans
      (by simpa using (Finset.card_le_card (Finset.sdiff_subset : U \ D ⊆ U)))
    intro p h
    obtain ⟨hu,hd⟩ := Finset.mem_sdiff.mp h
    have hm : p ∈ P := (Finset.mem_filter.mp hu).1
    by_contra! big
    exact hd (Finset.mem_filter.mpr ⟨hm,big⟩)
  have cover : P ⊆ ((Finset.range (K+1) ∪ A) ∪ Z) ∪ (((U \ D).biUnion F) ∪ D.biUnion F) := by
    intro r hr
    by_cases small : r ≤ K
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_range.mpr (by omega))))
    by_cases rem : r % 3 = 1
    swap
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hr,rem⟩)))
    have pr := (good hr).1
    have d := (Finset.dvd_prod_of_mem id hr).mul_left 1565001
    change r ∣ 1565001 * ∏ q ∈ P, q at d
    rw [← oddEq] at d
    rcases pr.dvd_mul.mp d with ds | dp
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,ds,by positivity⟩,rem⟩))
    obtain ⟨p,hm,hd⟩ := (pr.prime.dvd_finsetProd_iff _).mp dp
    have hu : p ∈ U := Finset.mem_filter.mpr ⟨hm, fun e => pr.not_dvd_one (e ▸ hd)⟩
    have hf : r ∈ F p := Finset.mem_filter.mpr ⟨hr,by omega,rem,hd.trans (Nat.ordCompl_dvd _ _)⟩
    apply Finset.mem_union_right
    by_cases hD : p ∈ D
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p,hD,hf⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p,Finset.mem_sdiff.mpr ⟨hu,hD⟩,hf⟩)
  have total := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have zcard : Z.card ≤ S := seed a P ha hp E
  have l := Finset.card_union_le (Finset.range (K+1) ∪ A) Z
  have l' := Finset.card_union_le (Finset.range (K+1)) A
  have r := Finset.card_union_le ((U \ D).biUnion F) (D.biUnion F)
  rw [Finset.card_range] at l'
  have partition := Finset.card_filter_add_card_filter_not
    (s := P) (fun p => ordCompl[2] (p+1) = 1)
  change _ + U.card = P.card at partition
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R1
