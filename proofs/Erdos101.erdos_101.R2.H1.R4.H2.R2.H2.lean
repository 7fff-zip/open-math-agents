import OMAReductions.R_Erdos101_erdos_101_R2_H1_R4_H2_R2
import Mathlib

/-! Popular labels. In each fibre of `y` pick a most frequent label `k v`. Let `U` be the elements whose
label is the popular one of their fibre and whose popular class has at least two members. Counting pairs
by first coordinate, an element `e` with a partner has at most `#class(e) ≤ #class(k (y e)) ≤ #(U ∩ fibre)`
partners, and swapping the double sum bounds the total by `n * #U`. -/

namespace Popular101

/-- In each fibre of `y` some label is at least as frequent as every other label. -/
theorem exists_popular {E Y K : Type} [DecidableEq E] [DecidableEq Y] [DecidableEq K] [Nonempty K]
    (T : Finset E) (y : E → Y) (D : E → K) :
    ∃ k : Y → K, ∀ v d, (T.filter (fun f => y f = v ∧ D f = d)).card ≤
      (T.filter (fun f => y f = v ∧ D f = k v)).card := by
  have h : ∀ v, ∃ kv : K, ∀ d, (T.filter (fun f => y f = v ∧ D f = d)).card ≤
      (T.filter (fun f => y f = v ∧ D f = kv)).card := by
    intro v
    obtain ⟨kv, -, hkv⟩ := Finset.exists_max_image (insert (Classical.arbitrary K) (T.image D))
      (fun d => (T.filter (fun f => y f = v ∧ D f = d)).card) (Finset.insert_nonempty _ _)
    refine ⟨kv, fun d => ?_⟩
    by_cases hd : d ∈ T.image D
    · exact hkv d (Finset.mem_insert_of_mem hd)
    · have h0 : T.filter (fun f => y f = v ∧ D f = d) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro f hf hfd
        exact hd (Finset.mem_image.mpr ⟨f, hf, hfd.2⟩)
      rw [h0]
      exact Nat.zero_le _
  choose k hk using h
  exact ⟨k, hk⟩

theorem popular {E Y K : Type} [DecidableEq E] [DecidableEq Y] [DecidableEq K] [Nonempty K]
    (T : Finset E) (y : E → Y) (D : E → K) (n : ℕ)
    (hn : ∀ v, (T.filter (fun e => y e = v)).card ≤ n) :
    ∃ k : Y → K, ∃ U ⊆ T,
      (T.offDiag.filter (fun p => y p.1 = y p.2 ∧ D p.1 = D p.2)).card ≤ n * U.card ∧
      ∀ e ∈ U, D e = k (y e) ∧ ∃ f ∈ T, e ≠ f ∧ y e = y f ∧ D e = D f := by
  obtain ⟨k, hk⟩ := exists_popular T y D
  set M : Y → Finset E := fun v => T.filter (fun f => y f = v ∧ D f = k v) with hM
  set U : Finset E := T.filter (fun u => D u = k (y u) ∧ 1 < (M (y u)).card) with hU
  set P := T.offDiag.filter (fun p => y p.1 = y p.2 ∧ D p.1 = D p.2) with hP
  have hUT : U ⊆ T := Finset.filter_subset _ _
  refine ⟨k, U, hUT, ?_, ?_⟩
  · -- pairs counted by their first coordinate
    have hfib : P.card = ∑ e ∈ T, (P.filter (fun p => p.1 = e)).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro p hp
      exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).1
    have hloc : ∀ e ∈ T, (P.filter (fun p => p.1 = e)).card ≤
        (U.filter (fun u => y u = y e)).card := by
      intro e he
      by_cases hne : (P.filter (fun p => p.1 = e)).Nonempty
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨hpP, hpe⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpo, hpy, hpD⟩ := Finset.mem_filter.mp hpP
        obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hpo
        -- class of e
        have h1 : (P.filter (fun p => p.1 = e)).card ≤
            (T.filter (fun f => y f = y e ∧ D f = D e)).card := by
          apply Finset.card_le_card_of_injOn (fun q => q.2)
          · intro q hq
            obtain ⟨hqP, hqe⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqo, hqy, hqD⟩ := Finset.mem_filter.mp hqP
            obtain ⟨-, hq2, -⟩ := Finset.mem_offDiag.mp hqo
            refine Finset.mem_filter.mpr ⟨hq2, ?_, ?_⟩
            · rw [← hqy, hqe]
            · rw [← hqD, hqe]
          · intro q hq r hr hqr
            have hq1 := (Finset.mem_filter.mp hq).2
            have hr1 := (Finset.mem_filter.mp hr).2
            exact Prod.ext (hq1.trans hr1.symm) hqr
        have h2 := hk (y e) (D e)
        have hC2 : 1 < (T.filter (fun f => y f = y e ∧ D f = D e)).card := by
          apply Finset.one_lt_card.mpr
          refine ⟨p.1, ?_, p.2, ?_, hp12⟩
          · exact Finset.mem_filter.mpr ⟨hp1, by rw [hpe], by rw [hpe]⟩
          · refine Finset.mem_filter.mpr ⟨hp2, ?_, ?_⟩
            · rw [← hpy, hpe]
            · rw [← hpD, hpe]
        have h3 : (M (y e)).card ≤ (U.filter (fun u => y u = y e)).card := by
          apply Finset.card_le_card
          intro u hu
          obtain ⟨huT, huy, huD⟩ := Finset.mem_filter.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huT, ?_, ?_⟩, huy⟩
          · rw [huy]; exact huD
          · rw [huy]; exact lt_of_lt_of_le hC2 h2
        exact h1.trans (h2.trans h3)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        exact Nat.zero_le _
    have hswap : ∑ e ∈ T, (U.filter (fun u => y u = y e)).card =
        ∑ u ∈ U, (T.filter (fun e => y e = y u)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : y u = y e
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    calc P.card = ∑ e ∈ T, (P.filter (fun p => p.1 = e)).card := hfib
      _ ≤ ∑ e ∈ T, (U.filter (fun u => y u = y e)).card := Finset.sum_le_sum hloc
      _ = ∑ u ∈ U, (T.filter (fun e => y e = y u)).card := hswap
      _ ≤ ∑ _u ∈ U, n := Finset.sum_le_sum (fun u _ => hn (y u))
      _ = n * U.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro e he
    obtain ⟨heT, hkD, hcard⟩ := Finset.mem_filter.mp he
    refine ⟨hkD, ?_⟩
    obtain ⟨f, hf, hfe⟩ := Finset.exists_mem_ne hcard e
    obtain ⟨hfT, hfy, hfD⟩ := Finset.mem_filter.mp hf
    exact ⟨f, hfT, fun h => hfe h.symm, hfy.symm, by rw [hkD, hfD]⟩

end Popular101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R4_H2_R2.H2 := by
  intro E Y K _ _ _ _ T y D n hn
  exact Popular101.popular T y D n hn
