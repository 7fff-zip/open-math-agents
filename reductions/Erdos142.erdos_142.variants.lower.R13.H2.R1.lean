import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13

/-! A translate cover converts a dense progression-free set into a coloring.
All points of a monochromatic progression then shift back by the same amount. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R13

/-- Cover an interval by translates of a dense subset, assigning a covering
translate to each point. Random shifts in an interval of length twice N
miss a given point with probability at most exp (-q * card A / (2 * N)). -/
def H1 : Prop :=
  ∀ (N j q : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → N ≤ 4 ^ j →
    4 * (N : ℝ) * (j + 1 : ℝ) ≤ (q : ℝ) * A.card →
    ∃ (c : ℕ → Fin (q + 1)) (t : Fin (q + 1) → ℤ),
      ∀ x ∈ Finset.Icc 1 N, ∃ y ∈ A, (y : ℤ) = (x : ℤ) + t (c x)

/-- The quantitative van der Waerden estimate needed here. Equation (1.3)
of Quasipolynomial Bounds for Arithmetic Progressions gives this for fixed k,
since every fixed power of log (j ^ 3 + 1) grows more slowly than j. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k % 5 ≤ 1 → ∀ᶠ j : ℕ in atTop,
    ∀ c : ℕ → Fin (j ^ 3 + 1), ∃ a d : ℕ, 0 < d ∧
      ∀ i < k, a + i * d ∈ Finset.Icc 1 (4 ^ j) ∧ c (a + i * d) = c a

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13.H2 := by
  intro cover monoAP k hk hmod δ hδ
  have hk' : 1 < k := by omega
  filter_upwards [monoAP k hk hmod, eventually_ge_atTop (1 : ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (8 / δ))]
    with j hmono hj hlarge
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer hk' (4 ^ j)
  rw [hcard]
  by_contra! hdense
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at hdense
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hδj : 8 ≤ δ * (j : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hδ).mp hlarge
  have hbudget : 4 * ((4 ^ j : ℕ) : ℝ) * (j + 1 : ℝ) ≤
      ((j ^ 3 : ℕ) : ℝ) * A.card := by
    push_cast
    calc
      _ = (4 : ℝ) ^ j * (4 * (j + 1)) := by ring
      _ ≤ (4 : ℝ) ^ j * (8 * j) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (4 : ℝ) ^ j * ((δ * j) * j) := by gcongr
      _ = (δ * (4 : ℝ) ^ j) * (j : ℝ) ^ 2 := by ring
      _ ≤ ((j : ℝ) * A.card) * (j : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hdense.le (sq_nonneg _)
      _ = _ := by ring
  obtain ⟨c, t, hcov⟩ := cover (4 ^ j) j (j ^ 3) A hA le_rfl hbudget
  obtain ⟨a, d, hd, hprog⟩ := hmono c
  have ha : a ∈ Finset.Icc 1 (4 ^ j) := by simpa using (hprog 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := hcov a ha
  apply (apFree_iff hk').mp hfree
  refine ⟨b, d, hd, fun i hi => ?_⟩
  obtain ⟨hx, hc⟩ := hprog i hi
  obtain ⟨y, hy, he⟩ := hcov _ hx
  rw [hc] at he
  push_cast at he
  have heq : (y : ℤ) = (b : ℤ) + (i : ℤ) * d := by linarith
  rwa [← (show y = b + i * d by exact_mod_cast heq)]

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R1
