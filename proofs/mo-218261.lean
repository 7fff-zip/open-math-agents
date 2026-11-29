import OMAStatements.S_mo_218261
import Mathlib

open OMA.S_mo_218261

theorem OMA.solution : type_of% @OMA.S_mo_218261.main := by
  classical
  intro X _ _
  constructor
  · rintro ⟨hl, hs⟩
    let K := CompactExhaustion.choice X
    have sep (n : ℕ) := exists_continuous_one_zero_of_isCompact (K.isCompact n)
      (isOpen_interior (s := K (n+1))).isClosed_compl
      (Set.disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
    choose f hone hzero hc hb using sep
    refine ⟨f, hc, hb, ?_, ?_⟩
    · intro x
      apply monotone_nat_of_le_succ
      intro n
      by_cases hx : x ∈ K (n+1)
      · simpa only [hone (n+1) hx, Pi.one_apply] using (hb n x).2
      · have h0 : f n x = 0 := hzero n (fun h => hx (interior_subset h))
        rw [h0]
        exact (hb _ x).1
    · intro x
      obtain ⟨k, hk⟩ := K.exists_mem x
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_ge_atTop k] with n hn
      exact (hone n (K.subset hn hk)).symm
  · rintro ⟨f, hc, _, _, hlim⟩
    have hpos (x : X) : ∃ n, 0 < f n x :=
      ((hlim x).eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
    have cover : ∀ x, ∃ n, x ∈ tsupport (f n) := by
      intro x
      obtain ⟨n, hn⟩ := hpos x
      exact ⟨n, subset_tsupport (f n) hn.ne'⟩
    have : WeaklyLocallyCompactSpace X := by
      constructor
      intro x
      obtain ⟨n, hn⟩ := hpos x
      refine ⟨tsupport (f n), hc n, Filter.mem_of_superset
        ((isOpen_lt continuous_const (f n).continuous).mem_nhds hn) ?_⟩
      intro z hz
      exact subset_tsupport (f n) (ne_of_gt hz)
    exact ⟨inferInstance, ⟨⟨fun n => tsupport (f n), hc, Set.iUnion_eq_univ_iff.mpr cover⟩⟩⟩
