import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12

/-!
Embed the initial segment of a progression-free set into the residues modulo
`3 * N`. Rectification keeps the image progression-free, so a cyclic density
bound with three logarithms gives a bound on the initial segment. For
`3 ≤ log N`, one logarithm absorbs the factor of three from the embedding.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1

open Filter Real Set

/-- Dense sets of residues contain a progression with nonzero step. The finite
quasipolynomial Szemerédi bound suffices here, since a progression among the
representatives also gives one modulo the modulus. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ M : ℕ in atTop, ∀ B : Set ℕ, B ⊆ Iio M →
    (M : ℝ) / (log (M : ℝ)) ^ 3 < B.ncard →
    ∃ a d : ℕ, 0 < d ∧ d < M ∧ ∀ i < k, (a + i * d) % M ∈ B

/-- Rectification on a short interval. Consecutive differences of the
representatives are congruent modulo M and lie strictly between -M/2 and M/2.
They therefore agree as integers. Reversing handles a negative difference. -/
def H2 : Prop :=
  ∀ k N M : ℕ, 2 ≤ k → 2 * N ≤ M → ∀ B : Set ℕ, B ⊆ Icc 1 N →
    (∃ a d : ℕ, 0 < d ∧ d < M ∧ ∀ i < k, (a + i * d) % M ∈ B) →
    ∃ b e : ℕ, 0 < e ∧ ∀ i < k, b + i * e ∈ B

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12.H2 := by
  intro hCyclic hLift k hk A hFree
  refine ⟨1, zero_lt_one, ?_⟩
  have hscale : Tendsto (fun N : ℕ ↦ 3 * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hlog : Tendsto (fun N : ℕ ↦ log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hscale.eventually (hCyclic k hk), hlog.eventually_ge_atTop 3,
    eventually_gt_atTop (0 : ℕ)] with N hmod hlarge hN
  let B := A ∩ Icc 1 N
  have hshort : B ⊆ Icc 1 N := inter_subset_right
  have hres : B ⊆ Iio (3 * N) := by
    intro x hx
    have hxN := (hshort hx).2
    change x < 3 * N
    omega
  have hcount : (B.ncard : ℝ) ≤ ((3 * N : ℕ) : ℝ) / log ((3 * N : ℕ) : ℝ) ^ 3 := by
    by_contra! h
    obtain ⟨b, e, he, hterms⟩ :=
      hLift k N (3 * N) (by omega) (by omega) B hshort (hmod B hres h)
    exact hFree ⟨b, e, he, fun i hi ↦ (hterms i hi).1⟩
  have hpos : 0 < log (N : ℝ) := by linarith
  have hmono : log (N : ℝ) ≤ log ((3 * N : ℕ) : ℝ) :=
    log_le_log (by exact_mod_cast hN) (by exact_mod_cast (show N ≤ 3 * N by omega))
  calc
    (B.ncard : ℝ) ≤ _ := hcount
    _ ≤ ((3 * N : ℕ) : ℝ) / log (N : ℝ) ^ 3 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hpos.le hmono 3)
    _ ≤ (N : ℝ) / log (N : ℝ) ^ (1 + (1 : ℝ)) := by
      rw [show (1 + (1 : ℝ)) = (2 : ℕ) by norm_num, rpow_natCast, pow_succ _ 2]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) N)
        (sq_nonneg (log (N : ℝ)))) (sub_nonneg.mpr hlarge)]

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R1
