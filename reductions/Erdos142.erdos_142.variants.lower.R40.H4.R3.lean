import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-! A covering by translates converts a dense progression-free set into a coloring
with few colors and no monochromatic progression. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- Greedy translate covering at scale N = 4^j. Each color is the shift
assigned to a point, so the number of colors counts the selected translates. -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) → S.Nonempty →
    ∃ t : ℕ → ℕ,
      (∀ x ∈ Finset.Icc 1 (4 ^ j), ∃ y ∈ S, x + 4 ^ j = t x + y) ∧
      (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) * S.card ≤
        8 * (j : ℝ) * (4 : ℝ) ^ j

/-- A quantitative multicolor van der Waerden bound. The chromatic number
of the progression hypergraph on this interval grows faster than j squared. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ C : ℝ, 0 < C → ∀ᶠ j : ℕ in atTop, ∀ t : ℕ → ℕ,
    (((Finset.Icc 1 (4 ^ j)).image t).card : ℝ) ≤ C * (j : ℝ) ^ 2 →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧
      t (a + i * d) = t a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H4 := by
  intro cover monoAP k hk
  have hk' : 1 < k := by omega
  apply littleO_of_blockDensity hk'
  intro δ hδ
  filter_upwards [monoAP k hk (8 / δ) (by positivity), eventually_ge_atTop 1] with j hAP hj
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk' (4 ^ j)
  rw [hcard]
  by_contra! hlarge
  have hmass : δ * (4 : ℝ) ^ j < (j : ℝ) * S.card := by
    rwa [← mul_div_assoc, lt_div_iff₀ (by positivity)] at hlarge
  have hne : S.Nonempty := by
    by_contra! hempty
    simp [hempty] at hmass
    linarith [show 0 < δ * (4 : ℝ) ^ j by positivity]
  obtain ⟨t, ht, hcount⟩ := cover j hj S hS hne
  let m : ℝ := ((Finset.Icc 1 (4 ^ j)).image t).card
  change m * S.card ≤ _ at hcount
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hbudget : m ≤ 8 / δ * (j : ℝ) ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hmass.le hm
    have hc := mul_le_mul_of_nonneg_left hcount (show 0 ≤ (j : ℝ) by positivity)
    have hp : (m * δ) * (4 : ℝ) ^ j ≤ (8 * (j : ℝ) ^ 2) * 4 ^ j := by
      calc
        _ = m * (δ * (4 : ℝ) ^ j) := by ring
        _ ≤ m * ((j : ℝ) * S.card) := hh
        _ = (j : ℝ) * (m * S.card) := by ring
        _ ≤ (j : ℝ) * (8 * j * (4 : ℝ) ^ j) := hc
        _ = _ := by ring
    have := le_of_mul_le_mul_right hp (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    exact this
  obtain ⟨a, d, hd, hprog⟩ := hAP t hbudget
  obtain ⟨b, _, hb⟩ := ht a (by simpa using (hprog 0 (by omega)).1)
  apply (apFree_iff hk').mp hfree
  refine ⟨b, d, hd, fun i hi => ?_⟩
  obtain ⟨y, hy, he⟩ := ht _ (hprog i hi).1
  rw [(hprog i hi).2] at he
  rwa [show b + i * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R3
