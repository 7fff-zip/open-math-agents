import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3

open Erdos142 Filter R_Erdos142_erdos_142_variants_lower_R40

/-- Cover the interval by translates of a given set, paying a logarithmic factor
in addition to the reciprocal of its density. Each point selects a covering translate. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) → A.Nonempty →
    ∃ q : ℕ, (q : ℝ) * A.card ≤ 8 * j * (4 : ℝ) ^ j ∧
      ∃ t : Fin q → ℤ, ∃ c : ℕ → Fin q, ∀ x ∈ Finset.Icc 1 (4 ^ j),
        ∃ y ∈ A, (y : ℤ) = x + t (c x)

/-- Quantitative five-term van der Waerden bound at a quadratic number of
colors in the logarithm of the interval length. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ᶠ j : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ C * (j : ℝ) ^ 2 →
    ∀ c : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧
      ∀ i < 5, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H3 := by
  intro hcover hramsey
  apply littleO_of_blockDensity (by decide : 1 < 5)
  intro δ hδ
  filter_upwards [hramsey (8 / δ) (by positivity), eventually_ge_atTop 1] with j hj hjpos
  obtain ⟨A, hA, hf, hcard⟩ := exists_maximizer (by decide : 1 < 5) (4 ^ j)
  rw [hcard]
  by_contra! h
  have hpow : (0 : ℝ) < 4 ^ j := by positivity
  rw [← mul_div_assoc, lt_div_iff₀ hpow] at h
  have hne : A.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn] at h
    simp at h
    exact (not_lt_of_ge (mul_nonneg hδ.le hpow.le)) h
  obtain ⟨q, hq, t, c, ht⟩ := hcover j hjpos A hA hne
  have hjr : (0 : ℝ) ≤ j := by positivity
  have hqc : (q : ℝ) ≤ 8 / δ * (j : ℝ) ^ 2 := by
    apply (le_of_mul_le_mul_right (a := δ * (4 : ℝ) ^ j) · (mul_pos hδ hpow))
    calc
      _ ≤ (q : ℝ) * (j * (A.card : ℝ)) := mul_le_mul_of_nonneg_left h.le (by positivity)
      _ = (q * (A.card : ℝ)) * j := by ring
      _ ≤ (8 * j * (4 : ℝ) ^ j) * j := mul_le_mul_of_nonneg_right hq hjr
      _ = _ := by field_simp
  obtain ⟨a, d, hd, hm⟩ := hj q hqc c
  obtain ⟨b, hb, he⟩ := ht a (by simpa using (hm 0 (by decide)).1)
  apply (apFree_iff (by decide : 1 < 5)).mp hf
  refine ⟨b, d, hd, fun i hi => ?_⟩
  obtain ⟨y, hy, he'⟩ := ht _ (hm i hi).1
  rw [(hm i hi).2] at he'
  push_cast at he'
  have hyb : y = b + i * d := by omega
  change b + i * d ∈ A
  rwa [← hyb]

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R3
