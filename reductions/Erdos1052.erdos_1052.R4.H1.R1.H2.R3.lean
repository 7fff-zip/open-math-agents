import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1

/-!
A maximum matching of divisibility pairs has at most twice as many endpoints as edges.
Every qualifying prime either belongs to those endpoints or divides one plus an endpoint.
Thus a local factor count and a bound on disjoint pairs suffice.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3

/-- Local bound on the number of odd prime divisors of a single shifted
prime that occur to exponent one in the unitary perfect number. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ((1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤ D

/-- A uniform bound on a matching of divisibility pairs among the odd
prime divisors occurring to exponent one. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ M : Finset (Finset ℕ), (M : Set (Finset ℕ)).PairwiseDisjoint id →
      (∀ e ∈ M, ∃ p ∈ S, ∃ q ∈ S, p < q ∧ p ∣ 1 + q ∧ e = {p, q}) →
      M.card ≤ K

/-- The union of a maximum disjoint family meets every nonempty edge. -/
lemma matching_cover (E : Finset (Finset ℕ)) :
    ∃ M ⊆ E, (M : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ e ∈ E, e.Nonempty → ∃ x ∈ e, x ∈ M.biUnion id := by
  classical
  let candidates := E.powerset.filter
    (fun M : Finset (Finset ℕ) => (M : Set (Finset ℕ)).PairwiseDisjoint id)
  have hempty : ∅ ∈ candidates := by simp [candidates]
  obtain ⟨M, hm, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, hempty⟩
  obtain ⟨hsub, hpair⟩ := Finset.mem_filter.mp hm
  have hME := Finset.mem_powerset.mp hsub
  refine ⟨M, hME, hpair, ?_⟩
  intro e he hne
  by_contra hmiss
  have hdisj (f) (hf : f ∈ M) : Disjoint e f := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hmiss ⟨x, hx, Finset.mem_biUnion.mpr ⟨f, hf, hy⟩⟩
  have hout : e ∉ M := by
    intro hin
    obtain ⟨x, hx⟩ := hne
    exact (Finset.disjoint_left.mp (hdisj e hin) hx) hx
  have hins : insert e M ∈ candidates := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he hME), ?_⟩
    rw [Finset.coe_insert]
    exact hpair.insert (fun f hf _ => hdisj f hf)
  have hle := hmax (insert e M) hins
  rw [Finset.card_insert_of_notMem hout] at hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1.H2 := by
  classical
  rintro ⟨D, hD⟩ ⟨K, hK⟩
  refine ⟨(K * 2) * (D + 1), fun n hn _ => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let edge := fun e : Finset ℕ => ∃ p ∈ S, ∃ q ∈ S, p < q ∧ p ∣ 1 + q ∧ e = {p, q}
  let E := S.powerset.filter edge
  obtain ⟨M, hME, hpair, hcover⟩ := matching_cover E
  have hedges (e) (he : e ∈ M) : edge e := (Finset.mem_filter.mp (hME he)).2
  have hsize := hK n hn M hpair hedges
  let C := M.biUnion id
  have hCS : C ⊆ S := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_powerset.mp (Finset.mem_filter.mp (hME he)).1) hxe
  have hC : C.card ≤ K * 2 := by
    refine (Finset.card_biUnion_le_card_mul M id 2 ?_).trans (Nat.mul_le_mul_right 2 hsize)
    intro e he
    obtain ⟨p, _, q, _, hpq, _, rfl⟩ := hedges e he
    simp [hpq.ne]
  let F := fun q : ℕ => (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  -- An edge is covered at its smaller endpoint or at its larger endpoint.
  apply le_trans (Finset.card_le_card (t := C.biUnion (fun q => insert q (F q))) ?_)
  · refine (Finset.card_biUnion_le_card_mul C _ (D + 1) ?_).trans (Nat.mul_le_mul_right _ hC)
    intro q hq
    obtain ⟨hqn, hq2, hq1⟩ := Finset.mem_filter.mp (hCS hq)
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hD n hn q hqn hq2 hq1) 1)
  · intro p hp
    obtain ⟨hpn, hp2, hp1, q, hqn, hq2, hqp, hq1, hle, hdvd⟩ := Finset.mem_filter.mp hp
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpn, hp2, hp1⟩
    have hqS : q ∈ S := Finset.mem_filter.mpr ⟨hqn, hq2, hq1⟩
    have hpq : p < q := by
      have := (Nat.prime_of_mem_primeFactors hpn).two_le
      omega
    have he : {p, q} ∈ E := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, p, hpS, q, hqS, hpq, hdvd, rfl⟩
      simp [Finset.insert_subset_iff, hpS, hqS]
    obtain ⟨x, hx, hxC⟩ := hcover _ he (Finset.insert_nonempty _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx <;> subst x
    · exact Finset.mem_biUnion.mpr ⟨_, hxC, Finset.mem_insert_self _ _⟩
    · have hpF : p ∈ F q := Finset.mem_filter.mpr
        ⟨(Nat.prime_of_mem_primeFactors hpn).mem_primeFactors hdvd (by omega), hp2, hp1⟩
      exact Finset.mem_biUnion.mpr ⟨q, hxC, Finset.mem_insert_of_mem hpF⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3
