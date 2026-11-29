import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2

/-! A maximal family of disjoint source pairs covers all shared odd primes.
Each endpoint accounts for at most the number of odd primes in one gcd. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1

open Finset

/-- Bound the odd prime factors that a single shifted component shares with
the complementary factor in the unitary divisor sum. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    let t := q ^ n.factorization q + 1
    (((Nat.gcd t (2 * n / t)).primeFactors).erase 2).card ≤ D

/-- Bound families of distinct odd primes for which two sources per prime
can be selected with all selected sources distinct. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ (P : Finset ℕ) (E : ℕ → Finset ℕ),
    P ⊆ n.primeFactors.erase 2 →
    (∀ p ∈ P, (E p).card = 2 ∧
      E p ⊆ n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1)) →
    (P : Set ℕ).PairwiseDisjoint E → P.card ≤ M

/-- The union of a maximum disjoint subfamily meets every nonempty member. -/
lemma exists_cover (S : Finset ℕ) (E : ℕ → Finset ℕ)
    (hne : ∀ p ∈ S, (E p).Nonempty) :
    ∃ P ⊆ S, (P : Set ℕ).PairwiseDisjoint E ∧
      ∀ p ∈ S, ∃ q ∈ E p, q ∈ P.biUnion E := by
  classical
  let F := S.powerset.filter (fun P : Finset ℕ => (P : Set ℕ).PairwiseDisjoint E)
  have hF : ∀ P, P ∈ F ↔ P ⊆ S ∧ (P : Set ℕ).PairwiseDisjoint E := by
    intro P
    simp [F]
  obtain ⟨P, hP, hmax⟩ := exists_max_image F card
    (⟨∅, (hF ∅).mpr (by simp)⟩ : F.Nonempty)
  obtain ⟨hsub, hdis⟩ := (hF P).mp hP
  refine ⟨P, hsub, hdis, ?_⟩
  intro p hp
  by_cases hpP : p ∈ P
  · obtain ⟨q, hq⟩ := hne p hp
    exact ⟨q, hq, mem_biUnion.mpr ⟨p, hpP, hq⟩⟩
  by_contra h
  have hsep : ∀ r ∈ P, Disjoint (E p) (E r) := by
    intro r hr
    exact disjoint_left.mpr fun q hq hqr => h ⟨q, hq, mem_biUnion.mpr ⟨r, hr, hqr⟩⟩
  have hins : insert p P ∈ F := by
    apply (hF _).mpr
    refine ⟨insert_subset hp hsub, ?_⟩
    rw [coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hdis, fun r hr _ => hsep r hr⟩
  have := hmax _ hins
  rw [card_insert_of_notMem hpP] at this
  omega

lemma dvd_complement {n p q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : r ≠ q)
    (hpr : p ∣ r ^ n.factorization r + 1) :
    p ∣ 2 * n / (q ^ n.factorization q + 1) := by
  let f := fun a : ℕ => a ^ n.factorization a + 1
  have hbal : n.primeFactors.prod f = 2 * n := by
    simpa only [f, Nat.add_comm 1] using OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  change p ∣ 2 * n / f q
  rw [← hbal, ← prod_erase_mul _ f hq, Nat.mul_div_cancel _ (Nat.succ_pos _)]
  exact hpr.trans (dvd_prod_of_mem f (mem_erase.mpr ⟨hne, hr⟩))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2.H1 := by
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨M * 2 * D, fun n hn => ?_⟩
  let sources := fun p : ℕ => n.primeFactors.filter (fun q => p ∣ q ^ n.factorization q + 1)
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ (sources p).card)
  change S.card ≤ _
  have pairs (p : ℕ) (hp : p ∈ S) : ∃ T ⊆ sources p, T.card = 2 :=
    exists_subset_card_eq (mem_filter.mp hp).2.2
  choose! E hsource htwo using pairs
  obtain ⟨P, hPS, hdis, hmeet⟩ := exists_cover S E (fun p hp =>
    card_pos.mp (by rw [htwo p hp]; decide))
  have hsize : P.card ≤ M := by
    apply hM n hn P E _ _ hdis
    · intro p hp
      obtain ⟨hmem, hne, _⟩ := mem_filter.mp (hPS hp)
      exact mem_erase.mpr ⟨hne, hmem⟩
    · exact fun p hp => ⟨htwo p (hPS hp), hsource p (hPS hp)⟩
  let U := P.biUnion E
  have hU : U.card ≤ M * 2 :=
    (card_biUnion_le_card_mul P E 2 fun p hp => (htwo p (hPS hp)).le).trans
      (Nat.mul_le_mul_right 2 hsize)
  have hprime : U ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨p, hp, hqp⟩ := mem_biUnion.mp hq
    exact (mem_filter.mp (hsource p (hPS hp) hqp)).1
  let G := fun q : ℕ =>
    let t := q ^ n.factorization q + 1
    ((Nat.gcd t (2 * n / t)).primeFactors).erase 2
  have hcover : S ⊆ U.biUnion G := by
    intro p hp
    obtain ⟨q, hq, hqU⟩ := hmeet p hp
    obtain ⟨r, hr, hrq⟩ := exists_mem_ne (by rw [htwo p hp]; decide : 1 < (E p).card) q
    obtain ⟨hqmem, hdiv⟩ := mem_filter.mp (hsource p hp hq)
    obtain ⟨hrmem, hdiv'⟩ := mem_filter.mp (hsource p hp hr)
    obtain ⟨hpmem, hp2, _⟩ := mem_filter.mp hp
    refine mem_biUnion.mpr ⟨q, hqU, mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ?_⟩⟩
    exact ⟨Nat.prime_of_mem_primeFactors hpmem,
      Nat.dvd_gcd hdiv (dvd_complement hn hqmem hrmem hrq hdiv'),
      (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)).ne'⟩
  exact (card_le_card hcover).trans ((card_biUnion_le_card_mul U G D
    (fun q hq => hD n hn q (hprime hq))).trans (Nat.mul_le_mul_right D hU))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R1
