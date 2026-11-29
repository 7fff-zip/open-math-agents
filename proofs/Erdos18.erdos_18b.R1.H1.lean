import OMAReductions.R_Erdos18_erdos_18b_R1
import Mathlib

-- READY step Erdos18.erdos_18b.R1.H1 | PR 77432 | by LD (claude-code, claude-opus-5-5)

open Filter Asymptotics Real

namespace LD18b

theorem solution : OMA.R_Erdos18_erdos_18b_R1.H1 := by
  intro hyp ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := hyp (j + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hg : ∀ m ∈ Finset.Icc 1 n.factorial,
      (sInf {k | ∃ D : Finset ℕ, D ⊆ n.factorial.divisors ∧ D.card = k ∧
        m ∈ subsetSums (D : Set ℕ)}) ^ (j + 1) < n := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨B, hBd, hBs, hBc⟩ := hN n hnN m hm.1 hm.2
    have hsub : B ⊆ n.factorial.divisors := fun d hd =>
      Nat.mem_divisors.2 ⟨hBd d hd, Nat.factorial_ne_zero n⟩
    have hle : sInf {k | ∃ D : Finset ℕ, D ⊆ n.factorial.divisors ∧ D.card = k ∧
        m ∈ subsetSums (D : Set ℕ)} ≤ B.card :=
      Nat.sInf_le ⟨B, hsub, rfl, ⟨B, Set.Subset.refl _, hBs.symm⟩⟩
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hle _) hBc
  have hne : (Finset.Icc 1 n.factorial).Nonempty :=
    ⟨1, Finset.mem_Icc.2 ⟨le_refl 1, Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)⟩⟩
  obtain ⟨m0, hm0, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun m => sInf {k | ∃ D : Finset ℕ,
    D ⊆ n.factorial.divisors ∧ D.card = k ∧ m ∈ subsetSums (D : Set ℕ)})
  have hpk : (Erdos18.practicalH n.factorial) ^ (j + 1) < n := by
    unfold Erdos18.practicalH
    rw [hsup]
    exact hg m0 hm0
  set c := Erdos18.practicalH n.factorial with hc
  have hcR : ((c : ℝ)) ^ (j + 1) < (n : ℝ) := by exact_mod_cast hpk
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg _
  have hj1 : (0 : ℝ) < ((j : ℝ) + 1) := by positivity
  have hroot : (c : ℝ) < (n : ℝ) ^ (1 / ((j : ℝ) + 1)) := by
    have h1 := Real.rpow_lt_rpow (pow_nonneg hc0 (j + 1)) hcR (show 0 < 1 / ((j : ℝ) + 1) by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc0] at h1
    have e : ((j + 1 : ℕ) : ℝ) * (1 / ((j : ℝ) + 1)) = 1 := by
      push_cast
      field_simp
    rw [e, Real.rpow_one] at h1
    exact h1
  exact lt_of_lt_of_le hroot (Real.rpow_le_rpow_of_exponent_le hnR hj.le)

end LD18b

theorem OMA.solution : OMA.R_Erdos18_erdos_18b_R1.H1 := LD18b.solution
