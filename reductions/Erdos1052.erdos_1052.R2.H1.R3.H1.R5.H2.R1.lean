import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5

/-! A full-order recipient divides the odd part of its source contribution.
The interval between them gives a packing bound in terms of separated
recipients and covers at individual cutoffs. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R1

-- Each recipient q has a source whose entire odd contribution is smaller
-- than the next selected recipient. Only an individual witness is needed.
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ U : Finset ℕ, (∀ q ∈ U, q ∈ n.primeFactors ∧ q ≠ 2 ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p ≠ 1 ∧
        q ∣ p ^ n.factorization p + 1 ∧ orderOf (p : ZMod q) = 2 * n.factorization p ∧
        ∀ r ∈ U, q < r → ordCompl[2] (p ^ n.factorization p + 1) < r) →
      U.card ≤ D

-- At each cutoff t, a bounded collection of sources and recipients covers
-- the full-order divisibilities from odd contributions at least t to primes at most t.
def H2 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ t : ℕ, ∃ S T : Finset ℕ, S.card + T.card ≤ W ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p ≠ 1 →
        t ≤ ordCompl[2] (p ^ n.factorization p + 1) →
        ∀ q ∈ n.primeFactors, q ≠ 2 → q ≤ t → q ∣ p ^ n.factorization p + 1 →
          orderOf (p : ZMod q) = 2 * n.factorization p → p ∈ S ∨ q ∈ T

-- Select the least right endpoint. The intervals it meets all contain it,
-- and each remaining interval begins strictly to its right.
lemma interval_packing (l u : ℕ → ℕ) (W : ℕ) (A : Finset ℕ)
    (valid : ∀ p ∈ A, l p ≤ u p)
    (width : ∀ t : ℕ, ∀ C ⊆ A, (∀ p ∈ C, l p ≤ t ∧ t ≤ u p) → C.card ≤ W) :
    ∃ B ⊆ A, (∀ p ∈ B, ∀ r ∈ B, p ≠ r → u p < l r ∨ u r < l p) ∧
      A.card ≤ B.card * W := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨a, ha, least⟩ := A.exists_min_image u hA
    let R := A.filter (fun p => u a < l p)
    have sub : R ⊆ A := Finset.filter_subset _ _
    have outside : a ∉ R := fun h => (not_lt_of_ge (valid a ha)) (Finset.mem_filter.mp h).2
    have strict : R ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => outside (eq ▸ ha)⟩
    obtain ⟨B, hB, sep, size⟩ := ih R strict (fun p hp => valid p (sub hp))
      (fun t C hc => width t C (hc.trans sub))
    have missed : (A \ R).card ≤ W := by
      apply width (u a) _ Finset.sdiff_subset
      intro p hp
      obtain ⟨h, hr⟩ := Finset.mem_sdiff.mp hp
      exact ⟨le_of_not_gt (fun hlt => hr (Finset.mem_filter.mpr ⟨h, hlt⟩)), least p h⟩
    have ab : a ∉ B := fun h => outside (hB h)
    refine ⟨insert a B, Finset.insert_subset ha (hB.trans sub), ?_, ?_⟩
    · intro p hp r hr ne
      rcases Finset.mem_insert.mp hp with pa | pb <;>
        rcases Finset.mem_insert.mp hr with ra | rb
      · exact (ne (pa.trans ra.symm)).elim
      · rw [pa]
        exact Or.inl (Finset.mem_filter.mp (hB rb)).2
      · rw [ra]
        exact Or.inr (Finset.mem_filter.mp (hB pb)).2
      · exact sep p pb r rb ne
    · rw [Finset.card_insert_of_notMem ab, Nat.add_mul, one_mul]
      have h := Finset.card_sdiff_add_card_eq_card sub
      omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5.H2 := by
  classical
  rintro ⟨D, separated⟩ ⟨W, cover⟩
  refine ⟨D * W, ?_⟩
  intro n hn four A sources f inj edges
  let u := fun p : ℕ => ordCompl[2] (p ^ n.factorization p + 1)
  have valid (p : ℕ) (hp : p ∈ A) : f p ≤ u p := by
    obtain ⟨hq, h2, hd, _⟩ := edges p hp
    have odd := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two h2
    exact Nat.le_of_dvd (Nat.ordCompl_pos 2 (Nat.succ_ne_zero _))
      (Nat.dvd_ordCompl_of_dvd_not_dvd hd (Nat.not_even_iff_odd.mpr odd ∘ even_iff_two_dvd.mpr))
  have width (t : ℕ) (C : Finset ℕ) (hc : C ⊆ A)
      (cross : ∀ p ∈ C, f p ≤ t ∧ t ≤ u p) : C.card ≤ W := by
    obtain ⟨S, T, budget, covers⟩ := cover n hn four t
    let B := C \ S
    have cb : B ⊆ C := Finset.sdiff_subset
    have image_sub : B.image f ⊆ T := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hC, hS⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpn, hp2, he⟩ := sources p (hc hC)
      obtain ⟨hrn, hr2, hd, ho⟩ := edges p (hc hC)
      exact (covers p hpn hp2 he (cross p hC).2 (f p) hrn hr2 (cross p hC).1 hd ho).resolve_left hS
    have image_card := Finset.card_le_card image_sub
    rw [Finset.card_image_of_injOn (inj.mono (show (B : Set ℕ) ⊆ A from cb.trans hc))] at image_card
    have other : C \ B ⊆ S := by
      intro p hp
      obtain ⟨hC, hB⟩ := Finset.mem_sdiff.mp hp
      by_contra hS
      exact hB (Finset.mem_sdiff.mpr ⟨hC, hS⟩)
    have := Finset.card_le_card other
    have := Finset.card_sdiff_add_card_eq_card cb
    omega
  obtain ⟨B, sub, apart, size⟩ := interval_packing f u W A valid width
  have short := separated n hn four (B.image f) (by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpn, hp2, he⟩ := sources p (sub hp)
    obtain ⟨hqn, hq2, hd, ho⟩ := edges p (sub hp)
    refine ⟨hqn, hq2, p, hpn, hp2, he, hd, ho, ?_⟩
    intro r hr hlt
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hr
    have ne : p ≠ s := fun h => (ne_of_lt hlt) (congrArg f h)
    exact (apart p hp s hs ne).resolve_right (not_lt_of_ge (hlt.le.trans (valid s (sub hs)))))
  rw [Finset.card_image_of_injOn (inj.mono (show (B : Set ℕ) ⊆ A from sub))] at short
  exact size.trans (Nat.mul_le_mul_right W short)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R5_H2_R1
