import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H3_R1

/-!
Partition a finite reciprocal sum by the integer binary logarithm of each positive term.
The block starting at `2 ^ j` lies in `[1, 2 ^ (j + 2)]`, where the finite density
estimate applies even for `j = 0`. Dividing its cardinality bound by `2 ^ j` costs a
constant factor of four. This is the dyadic argument of the openai/math formalization
in `OAI.Combinatorics.Progressions.Results.Reciprocal`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R1

open Erdos142 R_Erdos142_erdos_142_variants_lower_R40

/-- The length-five instance of the finite quantitative density bound in
Quasipolynomial Bounds for Arithmetic Progressions (Lean formulation). -/
def H1 : Prop :=
  ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∀ N : ℕ, 3 ≤ N →
    (r 5 N : ℝ) ≤ C * N * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ (1 + η))

/-- On dyadic scales the log-log saving eventually dominates an inverse square. -/
def H2 : Prop :=
  ∀ c η : ℝ, 0 < c → 0 < η →
    Summable (fun j : ℕ =>
      Real.exp (-c * Real.log (Real.log ((2 : ℝ) ^ (j + 2))) ^ (1 + η)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1.H1 := by
  classical
  rintro ⟨C, c, η, hC, hc, hη, hcount⟩ hseries A hA
  let w (j : ℕ) := Real.exp (-c * Real.log (Real.log ((2 : ℝ) ^ (j + 2))) ^ (1 + η))
  have hw : Summable (fun j => (4 * C) * w j) := (hseries c η hc hη).mul_left _
  apply summable_of_sum_le (fun n => Set.indicator_nonneg (fun i _ => by positivity) n)
    (c := ∑' j, (4 * C) * w j)
  intro S
  let T := S.filter (fun n => n ∈ A ∧ n ≠ 0)
  have hrestrict : ∑ n ∈ S, A.indicator (fun x => (x : ℝ)⁻¹) n = ∑ n ∈ T, (n : ℝ)⁻¹ := by
    dsimp only [T]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ∈ A <;> by_cases hz : n = 0 <;> simp [hn, hz, Set.indicator]
  rw [hrestrict, ← Finset.sum_fiberwise_of_maps_to
    (g := Nat.log 2) (t := T.image (Nat.log 2)) (fun n hn => Finset.mem_image_of_mem _ hn)]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (hw.sum_le_tsum _ (fun j _ => ?_))
  · let B := T.filter (fun n => Nat.log 2 n = j)
    have hmem {n : ℕ} (hn : n ∈ B) : n ∈ A ∧ n ≠ 0 ∧ Nat.log 2 n = j := by
      obtain ⟨hnT, hj⟩ := Finset.mem_filter.mp hn
      exact ⟨(Finset.mem_filter.mp hnT).2.1, (Finset.mem_filter.mp hnT).2.2, hj⟩
    have hsub : B ⊆ Finset.Icc 1 (2 ^ (j + 2)) := by
      intro n hn
      obtain ⟨_, hn0, hj⟩ := hmem hn
      have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      rw [hj] at hu
      exact Finset.mem_Icc.mpr ⟨by omega, hu.le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    have hf : (B : Set ℕ).IsAPOfLengthFree 5 :=
      fun U hU hAP => hA U (hU.trans (fun _ hn => (hmem hn).1)) hAP
    have hcard : (B.card : ℝ) ≤ C * (2 : ℝ) ^ (j + 2) * w j := by
      have hN : 3 ≤ 2 ^ (j + 2) := by
        rw [pow_add]
        have : 0 < (2 : ℕ) ^ j := by positivity
        omega
      exact (Nat.cast_le.mpr (card_le_r hsub hf)).trans (by
        simpa [w] using hcount (2 ^ (j + 2)) hN)
    calc
      ∑ n ∈ B, (n : ℝ)⁻¹ ≤ ∑ _n ∈ B, ((2 : ℝ) ^ j)⁻¹ := by
        apply Finset.sum_le_sum
        intro n hn
        obtain ⟨_, hn0, hj⟩ := hmem hn
        apply inv_anti₀ (by positivity)
        exact_mod_cast hj ▸ Nat.pow_log_le_self 2 hn0
      _ = (B.card : ℝ) / (2 : ℝ) ^ j := by simp [div_eq_mul_inv]
      _ ≤ (4 * C) * w j := by
        apply (div_le_iff₀ (by positivity)).mpr
        calc
          _ ≤ _ := hcard
          _ = _ := by rw [pow_add]; ring
  · dsimp only [w]
    positivity

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R1_H1_R1
