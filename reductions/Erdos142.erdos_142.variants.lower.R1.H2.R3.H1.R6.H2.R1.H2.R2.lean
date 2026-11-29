import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1
import Mathlib

/-!
# Step-truncation and Markov heavy-difference reduction for dyadic j-AP extension

H1 packages the two exact dyadic step-truncation fiber identities for sets S contained
in Icc 1 (2 ^ m): since j >= 3 ensures a + 2 * d <= 2 ^ m for a >= 1, every valid
common difference satisfies d <= 2 ^ (m - 1), and the pair-filter count equals the sum
of fixed-difference progression fiber cardinalities for both lengths j and j + 1.

H2 restricts the (j + 1)-AP extension core to a uniform subset D of heavy common
differences d <= 2 ^ (m - 1) satisfying both |D| >= (1/2) * 2^m * exp(-m^beta) and
fiber density >= 2^m * exp(-m^beta) for each d in D. By Markov splitting over D and
its complement, any dense collection of j-term progressions furnishes such a heavy set D.
-/
-- Credit: @drdedge

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2

open scoped Classical

def H1 : Prop :=
  ∀ (j m : ℕ) (S : Finset ℕ), 3 ≤ j → 1 ≤ m → S ⊆ Finset.Icc 1 (2 ^ m) →
    (((S ×ˢ Finset.Icc 1 (2 ^ m)).filter fun p =>
      ∀ i ∈ Finset.range j, p.1 + i * p.2 ∈ S).card =
        ∑ d ∈ Finset.Icc 1 (2 ^ (m - 1)),
          (S.filter fun a => ∀ i ∈ Finset.range j, a + i * d ∈ S).card) ∧
    ((((S ×ˢ Finset.Icc 1 (2 ^ m)).filter fun p =>
      ∀ i ∈ Finset.range j, p.1 + i * p.2 ∈ S).filter fun p =>
        p.1 + j * p.2 ∈ S).card =
        ∑ d ∈ Finset.Icc 1 (2 ^ (m - 1)),
          (S.filter fun a => ∀ i ∈ Finset.range (j + 1), a + i * d ∈ S).card)

def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ η : ℝ, 0 < η → ∃ β : ℝ, 0 < β ∧ ∃ M : ℕ,
    ∀ m ≥ max M 1, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 ^ m) →
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 ^ (m - 1)) →
        (1 / 2 : ℝ) * (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β) ≤ (D.card : ℝ) →
        (∀ d ∈ D, (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β) ≤
          ((S.filter fun a => ∀ i ∈ Finset.range j, a + i * d ∈ S).card : ℝ)) →
        (2 : ℝ) ^ (2 * m) * Real.exp (-(m : ℝ) ^ η) ≤
          ((∑ d ∈ D, (S.filter fun a => ∀ i ∈ Finset.range (j + 1), a + i * d ∈ S).card : ℕ) : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1.H2 := by
  intro hfib hcore j hj η hη
  obtain ⟨β, hβ, M, hstep⟩ := hcore j hj η hη
  refine ⟨β, hβ, max M 1, ?_⟩
  intro m hm S hS pairs starts hdense
  have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
  let F : ℕ → Finset ℕ := fun d => S.filter fun a => ∀ i ∈ Finset.range j, a + i * d ∈ S
  let G : ℕ → Finset ℕ := fun d => S.filter fun a => ∀ i ∈ Finset.range (j + 1), a + i * d ∈ S
  let I := Finset.Icc 1 (2 ^ (m - 1))
  let thresh : ℝ := (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β)
  let D := I.filter fun d => thresh ≤ ((F d).card : ℝ)
  let L := I.filter fun d => ¬ (thresh ≤ ((F d).card : ℝ))
  have hstarts_eq : starts.card = ∑ d ∈ I, (F d).card := (hfib j m S hj hm1 hS).1
  have hext_eq : (starts.filter fun p => p.1 + j * p.2 ∈ S).card = ∑ d ∈ I, (G d).card :=
    (hfib j m S hj hm1 hS).2
  have hsum_cast : (starts.card : ℝ) = ∑ d ∈ I, ((F d).card : ℝ) := by
    rw [hstarts_eq, Nat.cast_sum]
  have hsplit : ∑ d ∈ D, ((F d).card : ℝ) + ∑ d ∈ L, ((F d).card : ℝ) =
      ∑ d ∈ I, ((F d).card : ℝ) := by
    simpa [D, L] using
      Finset.sum_filter_add_sum_filter_not I (fun d => thresh ≤ ((F d).card : ℝ))
        (fun d => ((F d).card : ℝ))
  have hL_term : ∀ d ∈ L, ((F d).card : ℝ) ≤ thresh := by
    intro d hd
    exact le_of_not_ge (Finset.mem_filter.mp hd).2
  have hL_card : (L.card : ℝ) ≤ ((2 ^ (m - 1) : ℕ) : ℝ) := by
    have hc : L.card ≤ I.card := Finset.card_filter_le _ _
    have hI : I.card = 2 ^ (m - 1) := by simp [I]
    exact_mod_cast hc.trans_eq hI
  have htwo_pow : (2 : ℝ) * ((2 ^ (m - 1) : ℕ) : ℝ) = (2 : ℝ) ^ m := by
    have hnat : 2 * 2 ^ (m - 1) = 2 ^ m := by
      calc
        2 * 2 ^ (m - 1) = 2 ^ ((m - 1) + 1) := (pow_succ' 2 (m - 1)).symm
        _ = 2 ^ m := by rw [Nat.sub_add_cancel hm1]
    have hR : ((2 * 2 ^ (m - 1) : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, Nat.cast_pow] using hR
  have hpow2m : (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
    rw [← pow_add, show m + m = 2 * m by omega]
  have hthresh_nn : (0 : ℝ) ≤ thresh :=
    mul_nonneg (pow_nonneg (by norm_num) m) (Real.exp_pos _).le
  have hL_ub : ∑ d ∈ L, ((F d).card : ℝ) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * m) * Real.exp (-(m : ℝ) ^ β) := by
    calc
      ∑ d ∈ L, ((F d).card : ℝ) ≤ ∑ _d ∈ L, thresh := Finset.sum_le_sum hL_term
      _ = (L.card : ℝ) * thresh := by simp
      _ ≤ ((2 ^ (m - 1) : ℕ) : ℝ) * thresh := mul_le_mul_of_nonneg_right hL_card hthresh_nn
      _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * m) * Real.exp (-(m : ℝ) ^ β) := by
          have hhalf : ((2 ^ (m - 1) : ℕ) : ℝ) = (1 / 2 : ℝ) * (2 : ℝ) ^ m := by linarith
          rw [hhalf, hpow2m]
          dsimp [thresh]
          ring
  have hD_sum_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * m) * Real.exp (-(m : ℝ) ^ β) ≤
      ∑ d ∈ D, ((F d).card : ℝ) := by
    linarith
  have hF_ub : ∀ d ∈ D, ((F d).card : ℝ) ≤ (2 : ℝ) ^ m := by
    intro d _
    have hsubF : F d ⊆ Finset.Icc 1 (2 ^ m) := (Finset.filter_subset _ _).trans hS
    have hc : (F d).card ≤ 2 ^ m := (Finset.card_le_card hsubF).trans_eq (by simp)
    exact_mod_cast hc
  have hD_sum_ub : ∑ d ∈ D, ((F d).card : ℝ) ≤ (D.card : ℝ) * (2 : ℝ) ^ m := by
    calc
      ∑ d ∈ D, ((F d).card : ℝ) ≤ ∑ _d ∈ D, (2 : ℝ) ^ m := Finset.sum_le_sum hF_ub
      _ = (D.card : ℝ) * (2 : ℝ) ^ m := by simp
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := pow_pos (by norm_num) m
  have hD_card_lb : (1 / 2 : ℝ) * (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β) ≤ (D.card : ℝ) := by
    apply le_of_mul_le_mul_right _ h2m_pos
    calc
      ((1 / 2 : ℝ) * (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β)) * (2 : ℝ) ^ m
          = (1 / 2 : ℝ) * (2 : ℝ) ^ (2 * m) * Real.exp (-(m : ℝ) ^ β) := by
              rw [hpow2m]; ring
      _ ≤ ∑ d ∈ D, ((F d).card : ℝ) := hD_sum_lb
      _ ≤ (D.card : ℝ) * (2 : ℝ) ^ m := hD_sum_ub
  have hD_heavy : ∀ d ∈ D, (2 : ℝ) ^ m * Real.exp (-(m : ℝ) ^ β) ≤ ((F d).card : ℝ) := by
    intro d hd
    exact (Finset.mem_filter.mp hd).2
  have hcore_lb := hstep m hm S hS D (Finset.filter_subset _ _) hD_card_lb hD_heavy
  have hsum_sub : ∑ d ∈ D, (G d).card ≤ ∑ d ∈ I, (G d).card :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_castR : ((∑ d ∈ D, (G d).card : ℕ) : ℝ) ≤
      ((starts.filter fun p => p.1 + j * p.2 ∈ S).card : ℝ) := by
    rw [hext_eq]
    exact_mod_cast hsum_sub
  exact hcore_lb.trans hsum_castR

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2
