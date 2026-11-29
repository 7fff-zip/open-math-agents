import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40

/-! Density increments on affine subprogressions and iteration across powers of four. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2

open Erdos142 Filter OMA.R_Erdos142_erdos_142_variants_lower_R40

/-- Above the logarithmic threshold, a progression-free set has a fourfold
density increment on an arithmetic progression of roughly square-root length. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (4 ^ j) → (A : Set ℕ).IsAPOfLengthFree k →
    ε < (j : ℝ) * ((A.card : ℝ) / 4 ^ j) →
    ∃ a d : ℕ, 0 < d ∧ a + 4 ^ (j / 2) * d ≤ 4 ^ j ∧
      4 * ((A.card : ℝ) / 4 ^ j) ≤
        (((Finset.Icc 1 (4 ^ (j / 2))).filter (fun i => a + i * d ∈ A)).card : ℝ) /
          4 ^ (j / 2)

/-- A bounded density cannot sustain fourfold increments when the scale index
is repeatedly halved. The recurrence need only hold above each threshold. -/
def H2 : Prop :=
  ∀ f : ℕ → ℝ, (∀ j, 0 ≤ f j ∧ f j ≤ 1) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      ε < (j : ℝ) * f j → 4 * f j ≤ f (j / 2)) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, (j : ℝ) * f j ≤ δ

lemma affine_slice_free {k a d : ℕ} (hk : 1 < k) (hd : 0 < d)
    (A I : Finset ℕ) (hf : (A : Set ℕ).IsAPOfLengthFree k) :
    ((I.filter (fun i => a + i * d ∈ A)) : Set ℕ).IsAPOfLengthFree k := by
  apply (apFree_iff hk).2
  rintro ⟨b, e, he, h⟩
  apply (apFree_iff hk).1 hf
  refine ⟨a + b * d, e * d, Nat.mul_pos he hd, fun i hi => ?_⟩
  change a + b * d + i * (e * d) ∈ A
  simpa only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc] using
    (Finset.mem_filter.mp (h i hi)).2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R40.H4 := by
  intro hinc hiter k hk
  have hk' : 1 < k := by omega
  let f := fun j : ℕ => (r k (4 ^ j) : ℝ) / 4 ^ j
  apply littleO_of_blockDensity hk'
  apply hiter f
  · intro j
    obtain ⟨A, hA, -, he⟩ := exists_maximizer hk' (4 ^ j)
    dsimp [f]
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity), he]
    exact_mod_cast (show A.card ≤ 4 ^ j by simpa using Finset.card_le_card hA)
  · intro ε hε
    filter_upwards [hinc k hk ε hε] with j hj
    intro hlarge
    obtain ⟨A, hA, hf, he⟩ := exists_maximizer hk' (4 ^ j)
    change ε < (j : ℝ) * ((r k (4 ^ j) : ℝ) / 4 ^ j) at hlarge
    rw [he] at hlarge
    obtain ⟨a, d, hd, -, hgain⟩ := hj A hA hf hlarge
    let I := Finset.Icc 1 (4 ^ (j / 2))
    have hcard := card_le_r (Finset.filter_subset (fun i => a + i * d ∈ A) I)
      (affine_slice_free hk' hd A I hf)
    dsimp [f]
    rw [he]
    exact hgain.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R40_H4_R2
