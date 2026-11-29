import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31

-- Reduction Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R31.H2.R1 of step Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R31.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31_H2_R1

open Erdos142

/- The four-term case of the quasipolynomial progression bound, stated for
finite subsets of intervals. The constant absorbs the finitely many small scales. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (N : ℕ) (S : Finset ℕ), 1 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 4 →
        (S.card : ℝ) ≤ C * Real.exp (-c * (Real.log N) ^ ε) * N

/- Sampling the stretched exponential saving at geometric scales gives a
convergent series, by comparison with the inverse square of the index. -/
def H2 : Prop :=
  ∀ b c ε : ℝ, 1 < b → 0 < c → 0 < ε →
    Summable (fun j : ℕ ↦ Real.exp (-c * (Real.log (b ^ j)) ^ ε))

lemma attained (N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree 4 ∧
      S.card = r 4 N := by
  let sizes : Set ℕ := {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree 4)}
  have hne : sizes.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by decide : (0 : ℕ∞) < 4) hAP).elim
  have hb : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hf, he⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hf, he⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31.H2 := by
  rintro ⟨C, c, ε, _, hc, hε, hcard⟩ hseries
  apply Summable.of_nonneg_of_le (fun j ↦ by positivity) _ ((hseries 3 c ε (by norm_num) hc hε).mul_left C)
  intro j
  obtain ⟨S, hS, hfree, hsize⟩ := attained (3 ^ j)
  have h := hcard (3 ^ j) S (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (3 : ℕ)) j)) hS hfree
  rw [hsize] at h
  push_cast at h
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 3 ^ j)).mpr h

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R31_H2_R1
