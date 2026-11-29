import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R2

/-- Local concentration of even-exponent prime bases in a single square interval. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ x : ℕ, 2 ≤ x →
      (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        Even (n.factorization q) ∧ x ≤ q ∧ q < x ^ 2)).card ≤ B

/-- Length of a sequence of even-exponent prime bases growing at least by squaring. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ T : Finset ℕ, T ⊆ n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q)) →
      (∀ p ∈ T, ∀ q ∈ T, p < q → p ^ 2 ≤ q) → T.card ≤ L

lemma square_interval_bound (B L : ℕ) (S : Finset ℕ)
    (hmin : ∀ p ∈ S, 2 ≤ p)
    (hlocal : ∀ x : ℕ, 2 ≤ x → (S.filter (fun q => x ≤ q ∧ q < x ^ 2)).card ≤ B)
    (hseq : ∀ T ⊆ S, (∀ p ∈ T, ∀ q ∈ T, p < q → p ^ 2 ≤ q) → T.card ≤ L) :
    S.card ≤ L * B := by
  classical
  induction L generalizing S with
  | zero =>
    by_contra! h
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < S.card by simpa using h)
    have hsingle := hseq {p} (by simpa using hp) (by simp)
    simpa using hsingle
  | succ L ih =>
    by_cases hs : S.Nonempty
    · let x := S.min' hs
      have hx : x ∈ S := S.min'_mem hs
      have hx2 := hmin x hx
      have hlt : x < x ^ 2 := by nlinarith
      let U := S.filter (fun q => x ^ 2 ≤ q)
      have hu : U ⊆ S := Finset.filter_subset _ _
      have htail : U.card ≤ L * B := by
        apply ih U (fun p hp => hmin p (hu hp))
        · intro y hy
          exact (Finset.card_le_card (Finset.filter_subset_filter _ hu)).trans (hlocal y hy)
        · intro T hT hsep
          have hlarge (q) (hq : q ∈ T) : x ^ 2 ≤ q := (Finset.mem_filter.mp (hT hq)).2
          have hxT : x ∉ T := fun h => (Nat.not_le_of_gt hlt) (hlarge x h)
          have hext := hseq (insert x T) (Finset.insert_subset hx (hT.trans hu)) (by
            intro p hp q hq hpq
            rcases Finset.mem_insert.mp hp with rfl | hp
            · exact hlarge q ((Finset.mem_insert.mp hq).resolve_left (by omega))
            · rcases Finset.mem_insert.mp hq with rfl | hq
              · have := hlarge p hp
                omega
              · exact hsep p hp q hq hpq)
          rw [Finset.card_insert_of_notMem hxT] at hext
          omega
      let V := S.filter (fun q => x ≤ q ∧ q < x ^ 2)
      have hcover : S ⊆ V ∪ U := by
        intro q hq
        have hxq : x ≤ q := S.min'_le q hq
        by_cases h : q < x ^ 2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hxq, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, by omega⟩)
      have hb : V.card ≤ B := hlocal x hx2
      have hc := (Finset.card_le_card hcover).trans (Finset.card_union_le V U)
      rw [Nat.succ_mul]
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4.H2 := by
  rintro ⟨B, hB⟩ ⟨L, hL⟩
  refine ⟨L * B, fun n hn hs => ?_⟩
  apply square_interval_bound
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  · intro x hx
    simpa only [Finset.filter_filter, and_assoc] using hB n hn hs x hx
  · exact hL n hn hs

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R2
