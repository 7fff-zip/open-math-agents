import OMAReductions.R_Erdos124_erdos124_ne_zero_R1
import Mathlib

-- READY step Erdos124.erdos124.ne_zero.R1.H1 | PR 75555 | by LB1 (claude-code, claude-opus-5-5)

open Filter
open scoped Pointwise

namespace LB1e124

theorem card_two (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d) (h : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    2 ≤ D.card := by
  have hle : ∑ d ∈ D, (d - 1 : ℚ)⁻¹ ≤ ∑ d ∈ D, (2 : ℚ)⁻¹ := by
    apply Finset.sum_le_sum
    intro d hd
    have h3 : (3 : ℚ) ≤ d := by exact_mod_cast hD d hd
    apply inv_anti₀ (by norm_num)
    linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have h1 : (1 : ℚ) ≤ D.card * 2⁻¹ := le_trans h hle
  have h2 : (2 : ℚ) ≤ D.card := by linarith
  exact_mod_cast h2

theorem prod_ineq (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d) (h : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) := by
  have hcast : ∀ d ∈ D, ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
    intro d hd
    have := hD d hd
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hP : (0 : ℚ) < ∏ d ∈ D, ((d - 1 : ℕ) : ℚ) := by
    apply Finset.prod_pos
    intro d hd
    have := hD d hd
    have h2 : (2 : ℚ) ≤ ((d - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 2 ≤ d - 1)
    linarith
  have key : ∀ d ∈ D, (∏ e ∈ D, ((e - 1 : ℕ) : ℚ)) * ((d : ℚ) - 1)⁻¹ =
      ∏ e ∈ D.erase d, ((e - 1 : ℕ) : ℚ) := by
    intro d hd
    rw [← Finset.mul_prod_erase D _ hd, hcast d hd]
    have hne : (d : ℚ) - 1 ≠ 0 := by
      have := hD d hd
      have h3 : (3 : ℚ) ≤ d := by exact_mod_cast this
      linarith
    rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hsum : (∏ e ∈ D, ((e - 1 : ℕ) : ℚ)) * ∑ d ∈ D, ((d : ℚ) - 1)⁻¹ =
      ∑ d ∈ D, ∏ e ∈ D.erase d, ((e - 1 : ℕ) : ℚ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl key
  have h2 : (∏ e ∈ D, ((e - 1 : ℕ) : ℚ)) ≤ ∑ d ∈ D, ∏ e ∈ D.erase d, ((e - 1 : ℕ) : ℚ) := by
    rw [← hsum]
    calc (∏ e ∈ D, ((e - 1 : ℕ) : ℚ)) = (∏ e ∈ D, ((e - 1 : ℕ) : ℚ)) * 1 := (mul_one _).symm
      _ ≤ (∏ e ∈ D, ((e - 1 : ℕ) : ℚ)) * ∑ d ∈ D, ((d : ℚ) - 1)⁻¹ :=
        mul_le_mul_of_nonneg_left h hP.le
  exact_mod_cast h2

theorem bridge :
  (∀ k : ℕ, 1 ≤ k → ∀ D : Finset ℕ, 2 ≤ D.card → (∀ d ∈ D, 3 ≤ d) →
    (∏ d ∈ D, (d - 1)) ≤ (∑ d ∈ D, ∏ e ∈ D.erase d, (e - 1)) → D.gcd id = 1 →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ f : ℕ → Finset ℕ, ∑ d ∈ D, d ^ k * (∑ j ∈ f d, d ^ j) = n) →
  ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, Erdos124.sumsOfDistinctPowers d k := by
  intro hC k hk D hD hS hgcd
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  obtain ⟨N, hN⟩ := hC k hk1 D (card_two D hD hS) hD (prod_ineq D hD hS) hgcd
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨f, hf⟩ := hN n hn
  rw [← hf]
  refine Set.finsetSum_mem_finsetSum D _ (fun d => d ^ k * ∑ j ∈ f d, d ^ j) (fun d _ => ?_)
  simp only [Erdos124.sumsOfDistinctPowers, Set.mem_setOf_eq]
  refine ⟨(f d).map (addRightEmbedding k), ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_map] at hi
    obtain ⟨j, _, rfl⟩ := hi
    simp
  · rw [Finset.sum_map, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [addRightEmbedding_apply, pow_add, mul_comm]

end LB1e124

theorem OMA.solution : OMA.R_Erdos124_erdos124_ne_zero_R1.H1 := LB1e124.bridge
