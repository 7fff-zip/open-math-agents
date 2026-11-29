import OMAStatements.S_oeis_a285964
import Mathlib

/-! If the zeros are infinitely many then `a n ≥ n - 1`, so the ratio is eventually above `9/10`;
otherwise `a n` is eventually `0` and the ratio tends to `0`. Either way the limit is not `4/5`. -/

open OMA.S_oeis_a285964 Filter

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285964.main) := by
  intro h
  by_cases hinf : (setOf (fun i => 1 ≤ i ∧ A285963 i = 0)).Infinite
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (4 / 5 : ℝ) < 9 / 10)))
    have h2 := hN (N + 10) (by omega)
    have ha : N + 10 - 1 ≤ a (N + 10) := Nat.le_nth fun hf => absurd hf hinf
    have : (N : ℝ) + 9 ≤ a (N + 10) := by exact_mod_cast (by omega : N + 9 ≤ a (N + 10))
    rw [div_lt_iff₀ (by positivity)] at h2
    push_cast at h2
    linarith [N.cast_nonneg (α := ℝ)]
  · have hfin := Set.not_infinite.1 hinf
    refine absurd (tendsto_nhds_unique h ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) _ _).congr'
      (eventually_atTop.2 ⟨hfin.toFinset.card + 1, fun n hn => ?_⟩))) (by norm_num)
    simp [a, Nat.nth_of_card_le hfin (Nat.le_sub_of_add_le hn)]
