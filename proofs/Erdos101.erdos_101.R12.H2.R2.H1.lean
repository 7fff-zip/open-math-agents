import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2
import Mathlib

namespace OMAProof66238H1
open EuclideanGeometry
open scoped Classical

theorem main : OMA.R_Erdos101_erdos_101_R12_H2_R2.H1 := by
  intro S Q hQ
  by_cases hQe : Q = ∅
  · subst hQe
    exact ⟨S, ∅, ∅, subset_rfl, Finset.empty_subset _, Finset.empty_subset _,
      Finset.disjoint_empty_right _, Finset.union_empty _, by simp, by simp⟩
  obtain ⟨q₀, hq₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQe
  set n := S.card with hn
  have hn4 : 4 ≤ n := by
    obtain ⟨h1, h2, h3, h4, n12, n13, n14, n23, n24, n34⟩ := hQ q₀ hq₀
    have hsub : ({q₀.1, q₀.2.1, q₀.2.2.1, q₀.2.2.2} : Finset ℝ²) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
      Finset.card_insert_of_notMem (by simp [n23, n24]), Finset.card_pair n34] at this
    omega
  set good : ℝ² × ℝ² × ℝ² × ℝ² → Finset ℝ² → Prop :=
    fun q U => q.1 ∈ U ∧ q.2.2.2 ∈ U ∧ q.2.1 ∉ U ∧ q.2.2.1 ∉ U with hgood
  have hcnt : ∀ q ∈ Q, 2 ^ (n - 4) ≤ (S.powerset.filter (fun U => good q U)).card := by
    intro q hq
    obtain ⟨ha, hb, hc, hd, nab, nac, nad, nbc, nbd, ncd⟩ := hQ q hq
    set W := (((S.erase q.1).erase q.2.1).erase q.2.2.1).erase q.2.2.2 with hW
    have hWc : W.card = n - 4 := by
      rw [hW, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_erase_of_mem,
        Finset.card_erase_of_mem ha]
      · omega
      · exact Finset.mem_erase.mpr ⟨nab.symm, hb⟩
      · exact Finset.mem_erase.mpr ⟨nbc.symm, Finset.mem_erase.mpr ⟨nac.symm, hc⟩⟩
      · exact Finset.mem_erase.mpr ⟨ncd.symm, Finset.mem_erase.mpr ⟨nbd.symm,
          Finset.mem_erase.mpr ⟨nad.symm, hd⟩⟩⟩
    have hWm : ∀ x ∈ W, x ∈ S ∧ x ≠ q.1 ∧ x ≠ q.2.1 ∧ x ≠ q.2.2.1 ∧ x ≠ q.2.2.2 := by
      intro x hx
      simp only [hW, Finset.mem_erase] at hx
      exact ⟨hx.2.2.2.2, hx.2.2.2.1, hx.2.2.1, hx.2.1, hx.1⟩
    rw [← hWc, ← Finset.card_powerset]
    refine Finset.card_le_card_of_injOn (fun V => insert q.1 (insert q.2.2.2 V)) ?_ ?_
    · intro V hV
      have hVW := Finset.mem_powerset.mp hV
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · exact ha
        · exact hd
        · exact (hWm x (hVW hx)).1
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · intro h
        simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · exact nab h.symm
        · exact nbd h
        · exact (hWm _ (hVW h)).2.2.1 rfl
      · intro h
        simp only [Finset.mem_insert] at h
        rcases h with h | h | h
        · exact nac h.symm
        · exact ncd h
        · exact (hWm _ (hVW h)).2.2.2.1 rfl
    · intro V hV V' hV' he
      have hVW := Finset.mem_powerset.mp hV
      have hVW' := Finset.mem_powerset.mp hV'
      have a1 : q.1 ∉ insert q.2.2.2 V := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨nad, fun h => (hWm _ (hVW h)).2.1 rfl⟩
      have a2 : q.1 ∉ insert q.2.2.2 V' := by
        simp only [Finset.mem_insert, not_or]
        exact ⟨nad, fun h => (hWm _ (hVW' h)).2.1 rfl⟩
      have d1 : q.2.2.2 ∉ V := fun h => (hWm _ (hVW h)).2.2.2.2 rfl
      have d2 : q.2.2.2 ∉ V' := fun h => (hWm _ (hVW' h)).2.2.2.2 rfl
      simp only at he
      rw [← Finset.erase_insert d1, ← Finset.erase_insert d2, ← Finset.erase_insert a1,
        ← Finset.erase_insert a2, he]
  set cross : Finset ℝ² → ℕ := fun U => (Q.filter (fun q => good q U)).card with hcross
  have hswap : ∑ U ∈ S.powerset, cross U =
      ∑ q ∈ Q, (S.powerset.filter (fun U => good q U)).card := by
    simp only [hcross, Finset.card_filter]
    exact Finset.sum_comm
  have hpow : 2 ^ n = 16 * 2 ^ (n - 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]; congr 1; omega
  have hcmp : ∑ U ∈ S.powerset, Q.card ≤ ∑ U ∈ S.powerset, 16 * cross U := by
    rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul, ← Finset.mul_sum, hswap]
    calc 2 ^ n * Q.card = 16 * (Q.card * 2 ^ (n - 4)) := by rw [hpow]; ring
      _ = 16 * ∑ q ∈ Q, 2 ^ (n - 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_left 16 (Finset.sum_le_sum hcnt)
  obtain ⟨U, hU, hUc⟩ := Finset.exists_le_of_sum_le (Finset.powerset_nonempty S) hcmp
  have hUS : U ⊆ S := Finset.mem_powerset.mp hU
  refine ⟨U, S \ U, Q.filter (fun q => good q U), hUS, Finset.sdiff_subset, Finset.filter_subset _ _,
    Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hUS, hUc, ?_⟩
  intro q hq
  obtain ⟨hqQ, h1, h2, h3, h4⟩ := Finset.mem_filter.mp hq
  obtain ⟨ha, hb, hc, hd, -⟩ := hQ q hqQ
  exact ⟨h1, h2, Finset.mem_sdiff.mpr ⟨hb, h3⟩, Finset.mem_sdiff.mpr ⟨hc, h4⟩⟩

end OMAProof66238H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2.H1 := OMAProof66238H1.main
