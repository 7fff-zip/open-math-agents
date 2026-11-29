import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31

/-!
At scale `N = 2 ^ j`, cover the interval by translates of any set of
density greater than `1 / j ^ 2`. A monochromatic progression in the
coloring by translates pulls back to a progression in the original set
with the same common difference. This gives the upper bound `1 / j`
for the weighted extremal density.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1

open Erdos142 Filter
open scoped Topology

/-- Cover the interval by translates of a set of density greater than
the inverse square of its dyadic exponent. The color picks a covering
translate for each point. Random shifts from 0 through twice the interval
length give this bound by a union bound over the uncovered points. -/
def H1 : Prop :=
  ∀ᶠ j : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ j) →
    2 ^ j < A.card * j ^ 2 →
    ∃ (shift : Fin (j ^ 4) → ℕ) (color : ℕ → Fin (j ^ 4)),
      ∀ x ∈ Finset.Icc 1 (2 ^ j), ∃ b ∈ A, b + shift (color x) = x + 2 ^ j

/-- The quantitative van der Waerden bound needed for the cover.
For fixed even length `k ≥ 4`, eventually `W(k, j ^ 4) ≤ 2 ^ j`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 2 = 0 → ∀ᶠ j : ℕ in atTop,
    ∀ color : ℕ → Fin (j ^ 4), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (2 ^ j) ∧ color (a + i * d) = color a

lemma no_positive_step {A : Set ℕ} {k : ℕ} (hk : 1 < k) (hfree : A.IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  rintro ⟨a, d, hd, hmem⟩
  let T := (Finset.range k).image fun i => a + i * d
  have hcard : T.card = k := by
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro x y h
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
    simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hmem i (Finset.mem_range.mp hi)
  have hap' : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  have hle := hfree (T : Set ℕ) hsub hap'
  exact (not_le_of_gt hk) (by exact_mod_cast hle)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R31.H1 := by
  intro hcover hramsey k hk heven
  apply squeeze_zero' (Eventually.of_forall fun j => by positivity) _ tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [hcover, hramsey k hk heven, eventually_gt_atTop (0 : ℕ)] with j cover ramsey hj
  have hj2 : 0 < j ^ 2 := pow_pos hj _
  have hbound : r k (2 ^ j) ≤ 2 ^ j / j ^ 2 := by
    apply csSup_le'
    rintro _ ⟨A, hA, hfree, rfl⟩
    apply (Nat.le_div_iff_mul_le hj2).mpr
    by_contra! hdense
    obtain ⟨shift, color, hshift⟩ := cover A hA hdense
    obtain ⟨a, d, hd, hmono⟩ := ramsey color
    have ha := (hmono 0 (by omega)).1
    simp only [Nat.zero_mul, Nat.add_zero] at ha
    obtain ⟨b, _, hb⟩ := hshift a ha
    apply no_positive_step (by omega : 1 < k) hfree
    refine ⟨b, d, hd, fun i hi => ?_⟩
    obtain ⟨hx, hc⟩ := hmono i hi
    obtain ⟨y, hy, heq⟩ := hshift _ hx
    rw [hc] at heq
    have : y = b + i * d := by omega
    rw [← this]
    exact hy
  have hreal : (r k (2 ^ j) : ℝ) * (j : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := by
    exact_mod_cast (Nat.le_div_iff_mul_le hj2).mp hbound
  have hjpos : 0 < (j : ℝ) := by exact_mod_cast hj
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) hjpos).mpr
  nlinarith only [hreal]

end OMA.R_Erdos142_erdos_142_variants_lower_R31_H1_R1
