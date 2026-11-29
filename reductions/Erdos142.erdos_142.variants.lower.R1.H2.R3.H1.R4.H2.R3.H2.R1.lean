import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R3.H2.R1
-- Credit: @Dolcruz

/-!
# Tight bounding-interval normalization for large-scale k >= 5 density increment

`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3.H2` asks for a single-step
quasi-polynomial density increment for `k`-AP-free subsets `S ⊆ Icc 1 N` (`k ≥ 5`) under
`2 * k ^ 2 ≤ N` and `2 * k * S.card ≤ (2 * k - 1) * N`.

We reduce this step to tightly spanning subsets (`1 ∈ S ∧ N ∈ S`):
1. `H1`: Any nonempty `k`-AP-free `S ⊆ Icc 1 N` translates into a tight bounding interval
   `Icc 1 N'` (`1 ≤ N' ≤ N`) containing both endpoints `1` and `N'`, preserving cardinality,
   `k`-AP-freeness, and the consecutive-block ceiling `k * S'.card ≤ (k - 1) * (N' + k - 1)`.
2. `H2`: The parent step restricted to tightly spanning subsets (`1 ∈ S ∧ N ∈ S`).

In `main`, enlarging `A` to `max (A + 1) (log (4 * k ^ 2))` forces `4 * k ^ 2 ≤ N`.
If `2 * N' ≤ N`, the tight bounding subinterval `[min S, max S]` itself achieves density at least
`2 * |S| / N` and length `N' ≥ |S| ≥ N / exp (A' * log (4 * N / |S|) ^ B)`. Otherwise
`N < 2 * N'`, so `2 * k ^ 2 ≤ N'`, the scale condition transfers to `(N', S')`, `H1` supplies
`2 * k * S'.card ≤ (2 * k - 1) * N'`, and `H2` closes the density increment.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1

open Erdos142 Real Finset

private lemma filter_shift_card_eq {N N' s a' d M : ℕ} {S : Finset ℕ}
    (hprog' : ∀ j ∈ Finset.Icc 1 M, a' + d * j ∈ Finset.Icc 1 N') :
    ((Finset.Icc 1 M).filter (fun j => s + a' + d * j ∈ S)).card =
      ((Finset.Icc 1 M).filter
        (fun j => a' + d * j ∈ (Finset.Icc 1 N').filter (fun t => s + t ∈ S))).card := by
  refine Finset.card_bij (fun j _ => j) ?_ ?_ ?_
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjM, hmem⟩
    refine Finset.mem_filter.mpr ⟨hjM, Finset.mem_filter.mpr ⟨hprog' j hjM, ?_⟩⟩
    rwa [← add_assoc]
  · intro _ _ _ _ h
    exact h
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjM, hmem⟩
    rcases Finset.mem_filter.mp hmem with ⟨_, hmemS⟩
    refine ⟨j, Finset.mem_filter.mpr ⟨hjM, ?_⟩, rfl⟩
    rwa [add_assoc]

private lemma dens_transfer {N N' M Scard S'card : ℕ} {c0 : ℝ}
    (hScard : S'card = Scard) (hS_pos : (0 : ℝ) < (Scard : ℝ))
    (hN'_pos : (0 : ℝ) < (N' : ℝ)) (hN'N : N' ≤ N) (hc0 : 0 < c0) :
    (1 + min c0 1) * ((Scard : ℝ) / (N : ℝ)) * (M : ℝ) ≤
      (1 + c0) * ((S'card : ℝ) / (N' : ℝ)) * (M : ℝ) := by
  have h1 : (Scard : ℝ) / (N : ℝ) ≤ (S'card : ℝ) / (N' : ℝ) := by
    rw [show (S'card : ℝ) = (Scard : ℝ) by exact_mod_cast hScard]
    exact div_le_div_of_nonneg_left hS_pos.le hN'_pos (by exact_mod_cast hN'N)
  have h2 : 1 + min c0 1 ≤ 1 + c0 := by linarith [min_le_left c0 1]
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h2 h1 (by positivity) (by linarith)) hM_nn

private lemma block_to_half_dens {k N' Scard : ℕ} (hk : 5 ≤ k) (hN'2k2 : 2 * k ^ 2 ≤ N')
    (hblock' : k * Scard ≤ (k - 1) * (N' + k - 1)) :
    2 * k * Scard ≤ (2 * k - 1) * N' := by
  have hmul : 2 * (k * Scard) ≤ 2 * ((k - 1) * (N' + k - 1)) :=
    Nat.mul_le_mul_left 2 hblock'
  have hsq : 2 * (k - 1) * (k - 1) ≤ N' := by
    have h1 : (k - 1) * (k - 1) ≤ k ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul (Nat.sub_le k 1) (Nat.sub_le k 1)
    calc 2 * (k - 1) * (k - 1)
        = 2 * ((k - 1) * (k - 1)) := by ring
      _ ≤ 2 * k ^ 2 := Nat.mul_le_mul_left 2 h1
      _ ≤ N' := hN'2k2
  have hk_sub : 2 * k - 1 = 2 * (k - 1) + 1 := by omega
  have hN'_add : N' + k - 1 = N' + (k - 1) := by omega
  rw [hN'_add] at hmul
  rw [hk_sub]
  nlinarith

/-- Tight bounding-interval translation with consecutive `k`-block density ceiling on `S'`. -/
def H1 : Prop :=
  ∀ (k N : ℕ) (S : Finset ℕ), 2 ≤ k → 2 ≤ N → S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
    ∃ s N' : ℕ, 1 ≤ N' ∧ N' ≤ N ∧
      (∀ j ∈ Finset.Icc 1 N', s + j ∈ Finset.Icc 1 N) ∧
      let S' := (Finset.Icc 1 N').filter (fun j => s + j ∈ S)
      S'.card = S.card ∧ 1 ∈ S' ∧ N' ∈ S' ∧ (S' : Set ℕ).IsAPOfLengthFree k ∧
      k * S'.card ≤ (k - 1) * (N' + k - 1)

/-- Large-scale density increment for `k ≥ 5` restricted to tightly spanning subsets
(`1 ∈ S ∧ N ∈ S`). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
      ∀ (N : ℕ) (S : Finset ℕ), 2 * k ^ 2 ≤ N → S ⊆ Finset.Icc 1 N →
        1 ∈ S → N ∈ S → (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
        2 * k * S.card ≤ (2 * k - 1) * N →
        Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
        ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧
          (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
          (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
          (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤
            (((Finset.Icc 1 M).filter (fun j => a + d * j ∈ S)).card : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨A, B, c0, hA, hB, hc0, hstep⟩ := h2 k hk
  let A' : ℝ := max (A + 1) (Real.log (4 * (k : ℝ) ^ 2))
  have hA'_ge : A + 1 ≤ A' := le_max_left _ _
  have hA'_log : Real.log (4 * (k : ℝ) ^ 2) ≤ A' := le_max_right _ _
  refine ⟨A', B, min c0 1, by linarith, hB, lt_min hc0 zero_lt_one, ?_⟩
  intro N S hN2k2 hS hfree hpos _ hscale
  have hN2 : 2 ≤ N := by nlinarith
  obtain ⟨s, N', hN'1, hN'N, hshift, hScard, h1mem, hN'mem, hfree', hblock'⟩ :=
    h1 k N S (by omega) hN2 hS hfree hpos
  let S' : Finset ℕ := (Finset.Icc 1 N').filter (fun j => s + j ∈ S)
  have hS_le_N : S.card ≤ N := by
    have h := Finset.card_le_card hS
    rw [Nat.card_Icc] at h
    omega
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hpos
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h4_le : (4 : ℝ) ≤ 4 * (N : ℝ) / (S.card : ℝ) := by
    rw [le_div_iff₀ hS_pos]
    have : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hS_le_N
    linarith
  set u : ℝ := Real.log (4 * (N : ℝ) / (S.card : ℝ))
  have hlog4_gt1 : (1 : ℝ) < Real.log 4 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)]
    have h3 := Real.exp_one_lt_d9
    linarith
  have hu_ge_log4 : Real.log 4 ≤ u := Real.log_le_log (by norm_num) h4_le
  have hu_gt1 : (1 : ℝ) < u := lt_of_lt_of_le hlog4_gt1 hu_ge_log4
  have huB_ge_u : u ≤ u ^ B := by
    calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
      _ ≤ u ^ B := Real.rpow_le_rpow_of_exponent_le hu_gt1.le hB
  have huB_ge1 : (1 : ℝ) ≤ u ^ B := le_trans hu_gt1.le huB_ge_u
  have hexp_uB_ge4 : (4 : ℝ) ≤ Real.exp (u ^ B) := by
    calc (4 : ℝ) = Real.exp (Real.log 4) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hu_ge_log4
      _ ≤ Real.exp (u ^ B) := Real.exp_le_exp.mpr huB_ge_u
  have hexp_A'_ge : Real.exp ((A + 1) * u ^ B) ≤ Real.exp (A' * u ^ B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA'_ge (by positivity))
  have hexp_split : Real.exp ((A + 1) * u ^ B) = Real.exp (u ^ B) * Real.exp (A * u ^ B) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_pos : 0 < Real.exp (A' * u ^ B) := Real.exp_pos _
  have hN_ge_4k2 : 4 * k ^ 2 ≤ N := by
    have h4k2_pos : (0 : ℝ) < 4 * (k : ℝ) ^ 2 := by positivity
    have hle : Real.log (4 * (k : ℝ) ^ 2) ≤ A' * u ^ B := by
      calc Real.log (4 * (k : ℝ) ^ 2)
          ≤ A' := hA'_log
        _ = A' * 1 := (mul_one A').symm
        _ ≤ A' * u ^ B := mul_le_mul_of_nonneg_left huB_ge1 (by linarith)
    have hexp_4k2 : 4 * (k : ℝ) ^ 2 ≤ (N : ℝ) := by
      calc 4 * (k : ℝ) ^ 2
          = Real.exp (Real.log (4 * (k : ℝ) ^ 2)) := (Real.exp_log h4k2_pos).symm
        _ ≤ Real.exp (A' * u ^ B) := Real.exp_le_exp.mpr hle
        _ ≤ (N : ℝ) := hscale
    exact_mod_cast hexp_4k2
  by_cases hhalf : 2 * N' ≤ N
  · refine ⟨s, 1, N', Nat.one_pos, hN'1, ?_, ?_, ?_⟩
    · intro j hj
      simpa using hshift j hj
    · have hS_le_N' : S.card ≤ N' := by
        have h := Finset.card_le_card (Finset.filter_subset (fun j => s + j ∈ S) (Finset.Icc 1 N'))
        rw [Nat.card_Icc] at h
        omega
      have hexp_ge_ratio : 4 * (N : ℝ) / (S.card : ℝ) ≤ Real.exp (A' * u ^ B) := by
        have h1 : 4 * (N : ℝ) / (S.card : ℝ) = Real.exp u := (Real.exp_log (by positivity)).symm
        rw [h1]
        apply Real.exp_le_exp.mpr
        nlinarith
      have hdiv_le : (N : ℝ) / Real.exp (A' * u ^ B) ≤ (S.card : ℝ) := by
        rw [div_le_iff₀ hexp_pos]
        have hmul := (div_le_iff₀ hS_pos).mp hexp_ge_ratio
        nlinarith
      exact hdiv_le.trans (by exact_mod_cast hS_le_N')
    · have hfilt : ((Finset.Icc 1 N').filter (fun j => s + 1 * j ∈ S)).card = S.card := by
        simpa [S'] using hScard
      rw [hfilt]
      have hc1 : min c0 1 ≤ 1 := min_le_right c0 1
      have h2N' : (2 : ℝ) * (N' : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhalf
      have hratio : (S.card : ℝ) / (N : ℝ) * (N' : ℝ) ≤ (S.card : ℝ) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      have hratio_nn : 0 ≤ (S.card : ℝ) / (N : ℝ) * (N' : ℝ) := by positivity
      calc (1 + min c0 1) * ((S.card : ℝ) / (N : ℝ)) * (N' : ℝ)
          = (1 + min c0 1) * ((S.card : ℝ) / (N : ℝ) * (N' : ℝ)) := by ring
        _ ≤ 2 * ((S.card : ℝ) / 2) := mul_le_mul (by linarith) hratio hratio_nn (by norm_num)
        _ = (S.card : ℝ) := by ring
  · have hN'2k2 : 2 * k ^ 2 ≤ N' := by omega
    have hN'_pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (show 0 < N' by omega)
    have hS'_pos : 0 < S'.card := by rw [hScard]; exact hpos
    have hS'_sub : S' ⊆ Finset.Icc 1 N' := Finset.filter_subset _ _
    have hdens' : 2 * k * S'.card ≤ (2 * k - 1) * N' :=
      block_to_half_dens hk hN'2k2 hblock'
    set u' : ℝ := Real.log (4 * (N' : ℝ) / (S'.card : ℝ))
    have h4'_le : (4 : ℝ) ≤ 4 * (N' : ℝ) / (S'.card : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hS'_pos : (0 : ℝ) < (S'.card : ℝ))]
      have hcard_le : S'.card ≤ N' := by
        have h := Finset.card_le_card hS'_sub
        rw [Nat.card_Icc] at h
        omega
      have : (S'.card : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hcard_le
      linarith
    have hu'_pos : 0 ≤ u' := Real.log_nonneg (by linarith)
    have hu'_le : u' ≤ u := by
      apply Real.log_le_log (by positivity)
      rw [show (S'.card : ℝ) = (S.card : ℝ) by exact_mod_cast hScard]
      have h4N' : 4 * (N' : ℝ) ≤ 4 * (N : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hN'N) (by norm_num)
      exact div_le_div_of_nonneg_right h4N' hS_pos.le
    have hu'B_le : u' ^ B ≤ u ^ B := Real.rpow_le_rpow hu'_pos hu'_le (by linarith)
    have hexp'_le : Real.exp (A * u' ^ B) ≤ Real.exp (A * u ^ B) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu'B_le (by linarith))
    have hscale' : Real.exp (A * u' ^ B) ≤ (N' : ℝ) := by
      have h4e : 4 * Real.exp (A * u ^ B) ≤ (N : ℝ) := by
        have h1 : 4 * Real.exp (A * u ^ B) ≤ Real.exp (u ^ B) * Real.exp (A * u ^ B) :=
          mul_le_mul_of_nonneg_right hexp_uB_ge4 (Real.exp_nonneg _)
        linarith [hexp_split, hexp_A'_ge, hscale]
      have hNlt : (N : ℝ) < 2 * (N' : ℝ) := by exact_mod_cast (show N < 2 * N' by omega)
      linarith
    obtain ⟨a', d, M, hd, hM1, hprog', hMlen', hMdens'⟩ :=
      hstep N' S' hN'2k2 hS'_sub h1mem hN'mem hfree' hS'_pos hdens' hscale'
    refine ⟨s + a', d, M, hd, hM1, ?_, ?_, ?_⟩
    · intro j hj
      have hj' := hshift (a' + d * j) (hprog' j hj)
      rwa [add_assoc]
    · have hNlt : (N : ℝ) ≤ 2 * (N' : ℝ) := by exact_mod_cast (show N ≤ 2 * N' by omega)
      have h4e : 4 * Real.exp (A * u' ^ B) ≤ Real.exp (A' * u ^ B) := by
        calc 4 * Real.exp (A * u' ^ B)
            ≤ 4 * Real.exp (A * u ^ B) := by linarith
          _ ≤ Real.exp (u ^ B) * Real.exp (A * u ^ B) :=
                mul_le_mul_of_nonneg_right hexp_uB_ge4 (Real.exp_nonneg _)
          _ = Real.exp ((A + 1) * u ^ B) := hexp_split.symm
          _ ≤ Real.exp (A' * u ^ B) := hexp_A'_ge
      have hdiv : (N : ℝ) / Real.exp (A' * u ^ B) ≤ (N' : ℝ) / Real.exp (A * u' ^ B) := by
        rw [div_le_div_iff₀ hexp_pos (Real.exp_pos _)]
        nlinarith
      exact hdiv.trans hMlen'
    · rw [filter_shift_card_eq (N := N) hprog']
      exact (dens_transfer hScard hS_pos hN'_pos hN'N hc0).trans hMdens'

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R3_H2_R1
