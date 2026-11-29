import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13

/-! A cover by translates turns a dense progression-free set into a colouring
with few colours and no monochromatic progression. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R13 (apFree_iff exists_maximizer)

/-- Cover an interval by integer translates of a nonempty subset. The logarithmic
factor is the cost of covering every point: a uniformly random shift from
the difference interval hits each point with probability at least |S| / (2N). -/
def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 ^ j) → S.Nonempty →
    ∃ (m : ℕ) (t : Fin m → ℤ), 0 < m ∧ m * S.card ≤ 8 * j * 4 ^ j ∧
      ∀ x ∈ Finset.Icc 1 (4 ^ j : ℕ), ∃ c : Fin m, ∃ b ∈ S, (x : ℤ) = b + t c

/-- A quantitative van der Waerden bound at the colour scale needed by the cover.
The quasipolynomial density bound of OpenAI, Quasipolynomial Bounds for Arithmetic
Progressions, implies this by taking the largest colour class. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 5 ≤ 1 → ∀ C : ℝ, 0 < C → ∀ᶠ j : ℕ in atTop,
    ∀ m : ℕ, (m : ℝ) ≤ C * (j : ℝ) ^ 2 → ∀ col : ℕ → Fin m,
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧
        col (a + i * d) = col a

lemma cover_colouring {N m : ℕ} {S : Finset ℕ} {t : Fin m → ℤ} (hm : 0 < m)
    (cover : ∀ x ∈ Finset.Icc 1 N, ∃ c : Fin m, ∃ b ∈ S, (x : ℤ) = b + t c) :
    ∃ col : ℕ → Fin m, ∀ x ∈ Finset.Icc 1 N, ∃ b ∈ S, (x : ℤ) = b + t (col x) := by
  classical
  let col (x : ℕ) : Fin m := if hx : x ∈ Finset.Icc 1 N then
    Classical.choose (cover x hx) else ⟨0, hm⟩
  refine ⟨col, fun x hx => ?_⟩
  simpa only [col, dif_pos hx] using Classical.choose_spec (cover x hx)

lemma pullback_progression {k N m a d : ℕ} {S : Finset ℕ} {t : Fin m → ℤ}
    {col : ℕ → Fin m} (hk : 0 < k)
    (hcol : ∀ x ∈ Finset.Icc 1 N, ∃ b ∈ S, (x : ℤ) = b + t (col x))
    (hap : ∀ i < k, a + i * d ∈ Finset.Icc 1 N ∧ col (a + i * d) = col a) :
    ∃ b : ℕ, ∀ i < k, b + i * d ∈ S := by
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hap 0 hk).1
  obtain ⟨b, _, hb⟩ := hcol a ha
  refine ⟨b, fun i hi => ?_⟩
  obtain ⟨hmem, hsame⟩ := hap i hi
  obtain ⟨y, hy, he⟩ := hcol _ hmem
  rw [hsame, Nat.cast_add, hb] at he
  have eqInt : (b : ℤ) + ↑(i * d) = y := by linarith
  have eqNat : b + i * d = y := by exact_mod_cast eqInt
  rwa [eqNat]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13.H2 := by
  intro hcover hramsey k hk hmod δ hδ
  filter_upwards [eventually_ge_atTop 1, hramsey k hk hmod (8 / δ) (by positivity)]
    with j hj hmono
  obtain ⟨S, hS, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) (4 ^ j)
  rw [hcard]
  by_contra! hlarge
  have hprod : δ * (4 : ℝ) ^ j < (j : ℝ) * S.card := by
    rwa [← mul_div_assoc, lt_div_iff₀ (by positivity)] at hlarge
  have hspos : 0 < S.card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at hprod
    exact (not_lt_of_ge (by positivity)) hprod
  obtain ⟨m, t, hm, hcost, hcov⟩ := hcover j hj S hS (Finset.card_pos.mp hspos)
  have hcostR : (m : ℝ) * S.card ≤ 8 * (j : ℝ) * (4 : ℝ) ^ j := by
    exact_mod_cast hcost
  have hbudget : (m : ℝ) ≤ (8 / δ) * (j : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    apply le_of_mul_le_mul_right (a := (4 : ℝ) ^ j) _ (by positivity)
    calc
      (m : ℝ) * δ * 4 ^ j ≤ m * ((j : ℝ) * S.card) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod.le (Nat.cast_nonneg m)
      _ = (j : ℝ) * (m * S.card) := by ring
      _ ≤ j * (8 * (j : ℝ) * 4 ^ j) :=
        mul_le_mul_of_nonneg_left hcostR (Nat.cast_nonneg j)
      _ = _ := by ring
  obtain ⟨col, hcol⟩ := cover_colouring hm hcov
  obtain ⟨a, d, hd, hap⟩ := hmono m hbudget col
  obtain ⟨b, hb⟩ := pullback_progression (by omega) hcol hap
  exact (apFree_iff (by omega : 1 < k)).mp hfree ⟨b, d, hd, hb⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R2
