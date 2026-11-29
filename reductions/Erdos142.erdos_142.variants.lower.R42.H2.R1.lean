import OMAReductions.R_Erdos142_erdos_142_variants_lower_R42

/-!
Write N = 4^j. For the covering estimate, a shift chosen uniformly from
0 through 2N-1 covers a given point with probability |S|/(2N). With
4t(j+1) independent shifts the expected number of uncovered points is at
most N exp(-2(j+1)), which is less than one.

For the coloring estimate it suffices to have a quasipolynomial upper bound
on the multicolor van der Waerden number for fixed k, since the number of
colors grows only cubically in j. Applying the two estimates at t = j²
forces every progression-free set to have density less than 1/j².
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R42

/-- An interval can be covered by translates of a set of relative density
at least 1/t using at most 4t(j+1) shifts when the interval has length 4^j.
Writing a shift relative to 4^j allows displacements of either sign. -/
def H1 : Prop :=
  ∀ (j t : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 (4 ^ j) → 4 ^ j ≤ t * S.card →
    ∃ (shift : Fin (4 * t * (j + 1)) → ℕ) (color : ℕ → Fin (4 * t * (j + 1))),
      ∀ x ∈ Finset.Icc 1 (4 ^ j), ∃ b ∈ S, x + shift (color x) = 4 ^ j + b

/-- A quantitative van der Waerden bound on intervals of length 4^j,
with a palette growing cubically in j. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 2 = 0 → ∀ᶠ j : ℕ in atTop,
    ∀ color : ℕ → Fin (4 * j ^ 2 * (j + 1)),
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
        a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ color (a + i * d) = color a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R42.H2 := by
  intro cover ramsey k hk he
  have hk' : 1 < k := by omega
  have sparse : ∀ᶠ j : ℕ in atTop, j ^ 2 * r k (4 ^ j) < 4 ^ j := by
    filter_upwards [ramsey k hk he] with j hj
    obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer hk' (4 ^ j)
    rw [hcard]
    by_contra! hdense
    obtain ⟨shift, color, hcover⟩ := cover j (j ^ 2) S hS hdense
    obtain ⟨a, d, hd, hmono⟩ := hj color
    have ha : a ∈ Finset.Icc 1 (4 ^ j) := by simpa using (hmono 0 (by omega)).1
    obtain ⟨b, _, hb⟩ := hcover a ha
    apply (apFree_iff hk').mp hfree
    refine ⟨b, d, hd, fun i hi => ?_⟩
    obtain ⟨x, hx, hshift⟩ := hcover _ (hmono i hi).1
    rw [(hmono i hi).2] at hshift
    rwa [show b + i * d = x by omega]
  apply littleO_of_blockDensity hk'
  intro δ hδ
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / δ)
  filter_upwards [sparse, eventually_ge_atTop J] with j hs hj
  have hlarge : 1 / δ < (j : ℝ) := hJ.trans_le (by exact_mod_cast hj)
  have hjpos : (0 : ℝ) < j := (div_pos one_pos hδ).trans hlarge
  have hone := (div_lt_iff₀ hδ).mp hlarge
  have hs' : (j : ℝ) ^ 2 * r k (4 ^ j) < (4 : ℝ) ^ j := by exact_mod_cast hs
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a := (j : ℝ)) _ hjpos
  calc
    _ = (j : ℝ) ^ 2 * r k (4 ^ j) := by ring
    _ ≤ (4 : ℝ) ^ j := hs'.le
    _ ≤ (j : ℝ) * (δ * 4 ^ j) := by
      simpa only [one_mul, mul_assoc] using
        mul_le_mul_of_nonneg_right hone.le (show 0 ≤ (4 : ℝ) ^ j by positivity)

end OMA.R_Erdos142_erdos_142_variants_lower_R42_H2_R1
