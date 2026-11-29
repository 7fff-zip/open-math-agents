import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13

namespace OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1

open Erdos142 Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R13

/-- At reciprocal density, some family of translates covers a quarter interval's worth
of points. One can choose the shifts independently in the range from zero to N - 1
and average the size of the union. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N → N ≤ q * A.card →
    ∃ t : Fin q → ℕ, (∀ i, t i ≤ N) ∧
      N ≤ 4 * (Finset.univ.biUnion (fun i => A.map (addLeftEmbedding (t i)))).card

/-- A partial coloring of a fixed fraction of the doubled interval, using at most a
constant times the block exponent in colors, forces a monochromatic progression.
The color classes may overlap, since one can assign each covered point one color. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 2 ≤ k % 5 → ∀ C : ℕ, ∀ᶠ j : ℕ in atTop,
    ∀ B : Fin (C * j) → Finset ℕ,
      (∀ i, B i ⊆ Finset.Icc 1 (2 * 4 ^ j)) →
      4 ^ j ≤ 4 * (Finset.univ.biUnion B).card →
      ∃ i a d, 0 < d ∧ ∀ s < k, a + s * d ∈ B i

lemma translate_free {k t : ℕ} (hk : 1 < k) {A : Finset ℕ}
    (hA : (A : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ s < k, a + s * d ∈ A.map (addLeftEmbedding t) := by
  rintro ⟨a, d, hd, h⟩
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (h 0 (by omega))
  have ha : t + b = a := by simpa using hb
  apply (apFree_iff hk).mp hA
  refine ⟨b, d, hd, fun s hs => ?_⟩
  obtain ⟨x, hx, he⟩ := Finset.mem_map.mp (h s hs)
  change t + x = a + s * d at he
  rwa [show b + s * d = x by omega]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R13.H3 := by
  intro hcover hramsey k hk hmod δ hδ
  obtain ⟨C, hC⟩ := exists_nat_gt (1 / δ)
  have hCδ : 1 < (C : ℝ) * δ := (div_lt_iff₀ hδ).mp hC
  filter_upwards [hramsey k hk hmod C] with j hj
  obtain ⟨A, hA, hfree, hcard⟩ := exists_maximizer (k := k) (by omega) (4 ^ j)
  rw [hcard]
  by_contra! hlarge
  have hp : (0 : ℝ) < 4 ^ j := by positivity
  rw [← mul_div_assoc, lt_div_iff₀ hp] at hlarge
  have hsize : 4 ^ j ≤ (C * j) * A.card := by
    have hreal : (4 : ℝ) ^ j ≤ ((C : ℝ) * j) * A.card := calc
      _ ≤ ((C : ℝ) * δ) * 4 ^ j := by
        simpa using mul_le_mul_of_nonneg_right hCδ.le hp.le
      _ = (C : ℝ) * (δ * 4 ^ j) := mul_assoc _ _ _
      _ ≤ (C : ℝ) * (j * (A.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hlarge.le (Nat.cast_nonneg C)
      _ = _ := (mul_assoc _ _ _).symm
    exact_mod_cast hreal
  obtain ⟨t, ht, hmass⟩ := hcover (4 ^ j) (C * j) A (by positivity) hA hsize
  let B (i : Fin (C * j)) := A.map (addLeftEmbedding (t i))
  have hB i : B i ⊆ Finset.Icc 1 (2 * 4 ^ j) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hx)
    apply Finset.mem_Icc.mpr
    change 1 ≤ t i + x ∧ t i + x ≤ 2 * 4 ^ j
    have hi := ht i
    omega
  obtain ⟨i, a, d, hd, h⟩ := hj B hB hmass
  exact translate_free (by omega : 1 < k) hfree ⟨a, d, hd, h⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R13_H3_R1
