import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-! Transfer a multicolour five-term progression bound to interval density via translates. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2

open Erdos142 Filter R_Erdos142_erdos_142_variants_lower_R40

/-- A dense interval subset covers an interval of the same length by translates.
Random shifts among the possible differences give the logarithmic covering cost. -/
def H1 : Prop :=
  ∀ j t : ℕ, 1 ≤ j → 1 ≤ t → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) →
    8 * j * 4 ^ j ≤ t * S.card →
    ∃ f : ℕ → Fin t, ∀ c : Fin t, ∃ u v : ℕ,
      ∀ x ∈ Finset.Icc 1 (4 ^ j), f x = c → ∃ y ∈ S, x + u = y + v

/-- A quantitative multicolour van der Waerden bound for length five. -/
def H2 : Prop :=
  ∀ K : ℕ, 0 < K → ∀ᶠ j : ℕ in atTop, ∀ f : ℕ → Fin (K * j ^ 2), ∃ a d : ℕ, 0 < d ∧
    ∀ i < 5, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ f (a + i * d) = f a

lemma pullback_progression {S : Finset ℕ} {a d u v : ℕ} (hd : 0 < d)
    (h : ∀ i < 5, ∃ y ∈ S, a + i * d + u = y + v) :
    ¬ (S : Set ℕ).IsAPOfLengthFree 5 := by
  intro hf
  obtain ⟨b, _, hb⟩ := h 0 (by decide)
  simp only [zero_mul, add_zero] at hb
  apply (apFree_iff (by decide : 1 < 5)).mp hf
  refine ⟨b, d, hd, fun i hi => ?_⟩
  obtain ⟨y, hy, he⟩ := h i hi
  rwa [show b + i * d = y by omega]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H3 := by
  intro hcover hramsey
  apply littleO_of_blockDensity (by decide : 1 < 5)
  intro δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / δ)
  have hKR : (0 : ℝ) < K := (div_pos (by norm_num) hδ).trans hK
  have hKN : 0 < K := by exact_mod_cast hKR
  filter_upwards [hramsey K hKN, eventually_ge_atTop 1] with j hr hj
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  obtain ⟨S, hS, hf, he⟩ := exists_maximizer (by decide : 1 < 5) (4 ^ j)
  have hsmall : (K * j ^ 2) * S.card < 8 * j * 4 ^ j := by
    by_contra! h
    have ht : 0 < K * j ^ 2 := by positivity
    obtain ⟨f, hcols⟩ := hcover j (K * j ^ 2) hj ht S hS h
    obtain ⟨a, d, hd, hap⟩ := hr f
    obtain ⟨u, v, hc⟩ := hcols (f a)
    exact pullback_progression hd (fun i hi => hc _ (hap i hi).1 (hap i hi).2) hf
  have hs : ((K : ℝ) * (j : ℝ) ^ 2) * S.card < 8 * j * (4 : ℝ) ^ j := by
    exact_mod_cast hsmall
  have hscale := ((div_lt_iff₀ hδ).mp hK).le
  rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a := (K : ℝ) * j) _ (by positivity)
  calc
    _ = ((K : ℝ) * (j : ℝ) ^ 2) * S.card := by ring
    _ ≤ 8 * j * (4 : ℝ) ^ j := hs.le
    _ ≤ ((K : ℝ) * δ) * j * (4 : ℝ) ^ j := by gcongr
    _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H3_R2
