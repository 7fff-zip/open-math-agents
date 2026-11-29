import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4

/-!
Color each point by a translate of a putative large progression-free set that
covers it. A monochromatic progression then translates back into the set.
The cover costs one logarithm, so a fourth power of the logarithm in the
coloring theorem suffices for an inverse square in the density bound.
-/

-- Credit: @bennybuoy

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2

open Erdos142 Finset Filter Real

/-- Cover an interval by translates of any nonempty subset A. Sampling shifts
from the integers between 0 and 2N gives each point a hit probability of
at least |A| / (2N + 1). A union bound gives the logarithmic cost below. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (shift : Fin q → ℕ), 0 < q ∧
      (q : ℝ) * A.card ≤ 4 * N * log N ∧
      ∀ x ∈ Icc 1 N, ∃ j, ∃ b ∈ A, x + shift j = b + N

/-- A quantitative van der Waerden bound for a growing number of colors.
The quasipolynomial coloring threshold in section 8 of Quasipolynomial Bounds
for Arithmetic Progressions suffices, since every fixed power of log log N
is eventually smaller than log N. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ (log N) ^ 4 →
    ∀ color : ℕ → Fin q, ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
      a + i * d ∈ Icc 1 N ∧ color (a + i * d) = color a

private lemma excludes_terms {A : Finset ℕ} {a d k : ℕ} (hk : 3 ≤ k)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hmem : ∀ i < k, a + i * d ∈ A) : False := by
  let f (i : ℕ) := a + i * d
  let T := (range k).image f
  have hinj : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : T.card = k := by simp [T, card_image_of_injective _ hinj]
  have hset : (T : Set ℕ) = {a + i • d | (i : ℕ) (_ : i < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact hmem i (mem_range.mp hi)
  have hle := hfree T hsub ⟨a, d, by simp [hcard], hset⟩
  have : k ≤ 1 := by exact_mod_cast hle
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4.H1 := by
  classical
  intro hcover hmono k hk
  refine ⟨1, zero_lt_one, ?_⟩
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hcover, hmono k hk, hlog.eventually_ge_atTop 4] with N cover mono hlarge
  change 4 ≤ log (N : ℝ) at hlarge
  have hpos : 0 < log (N : ℝ) := by linarith
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  suffices h : r k N ≤ ⌊(N : ℝ) / (log N) ^ 2⌋₊ from
    (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))
  apply csSup_le'
  rintro _ ⟨A, hA, hfree, rfl⟩
  apply Nat.le_floor
  by_contra! hbig
  have hne : A.Nonempty := by
    apply card_pos.mp
    by_contra! hz
    rw [show A.card = 0 by omega, Nat.cast_zero] at hbig
    exact (by positivity : 0 ≤ (N : ℝ) / (log N) ^ 2).not_gt hbig
  obtain ⟨q, shift, hq, hcost, hhit⟩ := cover A hA hne
  have hbudget : (q : ℝ) ≤ (log N) ^ 4 := by
    have hdens := (div_lt_iff₀ (sq_pos_of_pos hpos)).mp hbig
    have hloss : 4 * (N : ℝ) * log N ≤ N * (log N) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hpos.le) (sub_nonneg.mpr hlarge)]
    apply le_of_not_gt
    intro hgt
    have hmul := mul_lt_mul_of_pos_right hgt
      (show (0 : ℝ) < A.card by exact_mod_cast card_pos.mpr hne)
    nlinarith only [hmul, hcost, hloss, mul_lt_mul_of_pos_right hdens (sq_pos_of_pos hpos)]
  let color (x : ℕ) : Fin q :=
    if hx : x ∈ Icc 1 N then (hhit x hx).choose else ⟨0, hq⟩
  have lift_point (x : ℕ) (hx : x ∈ Icc 1 N) :
      ∃ b ∈ A, x + shift (color x) = b + N := by
    simpa only [color, dif_pos hx] using (hhit x hx).choose_spec
  obtain ⟨a, d, hd, terms⟩ := mono q hbudget color
  obtain ⟨b, _, hb⟩ := lift_point a (by simpa using (terms 0 (by omega)).1)
  apply excludes_terms hk hfree hd (a := b)
  intro i hi
  obtain ⟨x, hx, heq⟩ := lift_point _ (terms i hi).1
  rw [(terms i hi).2] at heq
  rwa [show b + i * d = x by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R2
