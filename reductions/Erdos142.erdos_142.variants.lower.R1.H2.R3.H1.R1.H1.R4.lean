import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1
import Mathlib

/-!
# Finite-field affine normalization for cyclic k-AP counting (`Erdos142.R1.H2.R3.H1.R1.H1.R4`)

`OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1.H1` asks, for every `k ≥ 4`, for
constants `C, c, ε > 0` such that any subset `A : Finset (ZMod p)` (`p` prime) with
`C * p * exp (-c * log(p) ^ ε) < A.card` contains strictly more than `p` ordered `k`-term
arithmetic progressions `(u.1, u.2) ∈ ZMod p × ZMod p`.

By 2-transitivity of the affine group on the finite field `ZMod p`:
1. `H1`: Any subset `A : Finset (ZMod p)` (`p` prime) with `2 ≤ A.card` is affinely equivalent
   to a subset `A' : Finset (ZMod p)` containing `0` and `1` with identical cardinality and
   identical ordered `k`-AP count.
2. `H2`: The exact same cyclic `k`-AP counting threshold restricted to normalized sets `A`
   satisfying `0 ∈ A` and `1 ∈ A`.

In `main`, applying `H2` to `{0, 1}` for any odd prime `p ≥ 3` forces
`2 ≤ C * p * exp (-c * log(p) ^ ε)` (since `{0, 1}` has only `2 < p` ordered `k`-APs for `k ≥ 4`),
and raising `C` for `p = 2` guarantees `2 ≤ A.card` for every prime `p`, reducing unconditionally to `H2`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4

open Finset Real

/-- Affine 2-transitivity normalization in `ZMod p`: every subset `A` of size at least `2`
maps to a subset `A'` containing `0` and `1` with identical cardinality and ordered `k`-AP count. -/
def H1 : Prop :=
  ∀ (k p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
    ∀ A : Finset (ZMod p), 2 ≤ A.card →
      ∃ A' : Finset (ZMod p), A'.card = A.card ∧ (0 : ZMod p) ∈ A' ∧ (1 : ZMod p) ∈ A' ∧
        (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A').card =
        (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card

/-- Ordered `k`-AP counting threshold in `ZMod p` restricted to normalized subsets `A`
containing both `0` and `1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (p : ℕ) (hp : p.Prime), letI : NeZero p := ⟨hp.ne_zero⟩
      ∀ A : Finset (ZMod p), (0 : ZMod p) ∈ A → (1 : ZMod p) ∈ A →
        C * p * exp (-c * log (p : ℝ) ^ ε) < A.card →
        p < (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ A).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1.H1 := by
  classical
  intro h1 h2 k hk
  obtain ⟨C, c, ε, hC, hc, hε, hcount⟩ := h2 k hk
  let C' : ℝ := max C (2 / ((2 : ℝ) * exp (-c * log (2 : ℝ) ^ ε)))
  have hC'_pos : 0 < C' := lt_of_lt_of_le hC (le_max_left _ _)
  have hC_le : C ≤ C' := le_max_left _ _
  refine ⟨C', c, ε, hC'_pos, hc, hε, ?_⟩
  intro p hp
  letI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  intro A hA
  have hA_orig : C * p * exp (-c * log (p : ℝ) ^ ε) < A.card := by
    have hmul : C * p * exp (-c * log (p : ℝ) ^ ε) ≤ C' * p * exp (-c * log (p : ℝ) ^ ε) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg p))
        (exp_nonneg _)
    linarith
  by_cases hp2 : p = 2
  · subst hp2
    have hC'2 : (2 : ℝ) ≤ C' * (2 : ℝ) * exp (-c * log (2 : ℝ) ^ ε) := by
      have hpos2 : 0 < (2 : ℝ) * exp (-c * log (2 : ℝ) ^ ε) := by positivity
      have h1 : 2 / ((2 : ℝ) * exp (-c * log (2 : ℝ) ^ ε)) ≤ C' := le_max_right _ _
      have h2 := (div_le_iff₀ hpos2).mp h1
      linarith
    have hcard_le : A.card ≤ 2 := by
      calc A.card ≤ (univ : Finset (ZMod 2)).card := Finset.card_le_univ A
        _ = 2 := ZMod.card 2
    have hcard_real : (A.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le
    push_cast at hA
    linarith
  · have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hcard2 : 2 ≤ A.card := by
      by_contra hlt
      have hA1 : (A.card : ℝ) ≤ 1 := by exact_mod_cast (show A.card ≤ 1 by omega)
      let B : Finset (ZMod p) := {0, 1}
      have h0ne1 : (0 : ZMod p) ≠ 1 := zero_ne_one
      have hBcard : B.card = 2 := Finset.card_pair h0ne1
      have hB0 : (0 : ZMod p) ∈ B := by simp [B]
      have hB1 : (1 : ZMod p) ∈ B := by simp [B]
      have hB_thresh : C * p * exp (-c * log (p : ℝ) ^ ε) < (B.card : ℝ) := by
        rw [hBcard]
        push_cast
        linarith
      have hgt := hcount p hp B hB0 hB1 hB_thresh
      have hsub : (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ B) ⊆ B ×ˢ {(0 : ZMod p)} := by
        intro u hu
        have hall := (Finset.mem_filter.mp hu).2
        have h0m : u.1 ∈ B := by simpa using hall ⟨0, by omega⟩
        have h1m : u.1 + u.2 ∈ B := by simpa using hall ⟨1, by omega⟩
        have h2m : u.1 + (2 : ZMod p) * u.2 ∈ B := by simpa using hall ⟨2, by omega⟩
        have hu2 : u.2 = 0 := by
          by_contra hd
          have h2ne0 : (2 : ZMod p) ≠ 0 := by
            intro h2z
            have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
            have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
            omega
          simp only [B, Finset.mem_insert, Finset.mem_singleton] at h0m h1m h2m
          rcases h0m with h00 | h01
          · rcases h1m with h10 | h11
            · exact hd (by linear_combination h10 - h00)
            · rcases h2m with h20 | h21
              · have hu2_eq : u.2 = 1 := by linear_combination h11 - h00
                rw [h00, hu2_eq] at h20
                exact h2ne0 (by linear_combination h20)
              · exact hd (by linear_combination h21 - h11)
          · rcases h1m with h10 | h11
            · rcases h2m with h20 | h21
              · exact hd (by linear_combination h20 - h10)
              · have hu2_eq : u.2 = -1 := by linear_combination h10 - h01
                rw [h01, hu2_eq] at h21
                exact h2ne0 (by linear_combination -h21)
            · exact hd (by linear_combination h11 - h01)
        exact Finset.mem_product.mpr ⟨h0m, Finset.mem_singleton.mpr hu2⟩
      have hle_B : (univ.filter fun u : ZMod p × ZMod p =>
          ∀ i : Fin k, u.1 + (i.val : ZMod p) * u.2 ∈ B).card ≤ 2 := by
        calc _ ≤ (B ×ˢ {(0 : ZMod p)}).card := Finset.card_le_card hsub
          _ = B.card * 1 := by rw [Finset.card_product, Finset.card_singleton]
          _ = 2 := by simp [hBcard]
      omega
    obtain ⟨A', hA'card, h0, h1m, heq_cnt⟩ := h1 k p hp A hcard2
    rw [← heq_cnt]
    exact hcount p hp A' h0 h1m (by rw [hA'card]; exact hA_orig)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R4
