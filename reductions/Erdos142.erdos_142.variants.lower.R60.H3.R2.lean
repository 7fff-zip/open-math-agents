import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60

/-!
If A has density greater than 1 / (log N)^2, the covering estimate gives
at most 4 (log N)^3 translates of A covering the shifted interval. A progression in one translate pulls back to a
progression in the original set with the same common difference.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2

open Erdos142 Filter Real

/-- Quantitative van der Waerden in its covering form. The triangular iteration
in Quasipolynomial Bounds for Arithmetic Progressions gives an interval
threshold exponential in a fixed power of the logarithm of the color
count. This suffices for the polylogarithmic number of colors below. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 5 ∨ k % 7 = 6) → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ 4 * log (N : ℝ) ^ 3 →
    ∀ U : Fin q → Set ℕ, (∀ x ∈ Finset.Icc 1 N, ∃ j, x ∈ U j) →
      ∃ (j : Fin q) (a d : ℕ), 0 < d ∧ ∀ i < k, a + i * d ∈ U j

/-- Cover a shifted interval by translates of any nonempty subset of the
original interval. Each point of the shifted interval has exactly |A|
favorable shifts among the 2N shifts from 0 to 2N-1. Independent choices
and the union bound give the stated cost for sufficiently large N. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ (q : ℕ) (t : Fin q → ℕ), (q : ℝ) * A.card ≤ 4 * N * log (N : ℝ) ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ (j : Fin q) (b : ℕ), b ∈ A ∧ N + x = t j + b

lemma excludes_progression {A : Finset ℕ} {k a d : ℕ} (hk : 1 < k)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hterms : ∀ i < k, a + i * d ∈ A) : False := by
  let f (i : ℕ) := a + i * d
  let P := (Finset.range k).image f
  have hinj : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : P.card = k := by simp [P, Finset.card_image_of_injective _ hinj]
  have hset : (P : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [P, f]
  have hsub : (P : Set ℕ) ⊆ (A : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hsmall := hfree _ hsub ⟨a, d, by simp [hcard], hset⟩
  exact (show (1 : ℕ∞) < k by exact_mod_cast hk).not_ge hsmall

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60.H3 := by
  intro hRamsey hCover k hk hmod
  refine ⟨1, zero_lt_one, ?_⟩
  have hLog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hRamsey k hk hmod, hCover,
    hLog.eventually (eventually_gt_atTop (0 : ℝ))] with N hR hC hL
  change 0 < log (N : ℝ) at hL
  norm_num
  have hbound : r k N ≤ ⌊(N : ℝ) / log (N : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro _ ⟨A, hsub, hfree, rfl⟩
    apply Nat.le_floor
    by_contra! hdense
    have hpos : 0 < (A.card : ℝ) := lt_of_le_of_lt (by positivity) hdense
    have hne : A.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
    obtain ⟨q, t, hcost, hcover⟩ := hC A hsub hne
    have hN := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hdense
    have hq : (q : ℝ) ≤ 4 * log (N : ℝ) ^ 3 := by
      apply le_of_mul_le_mul_right _ hpos
      calc
        (q : ℝ) * A.card ≤ 4 * N * log (N : ℝ) := hcost
        _ ≤ 4 * ((A.card : ℝ) * log (N : ℝ) ^ 2) * log (N : ℝ) := by gcongr
        _ = _ := by ring
    let U (j : Fin q) : Set ℕ := {x | ∃ b ∈ A, N + x = t j + b}
    obtain ⟨j, a, d, hd, hterms⟩ := hR q hq U hcover
    obtain ⟨b, _, hstart⟩ := hterms 0 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at hstart
    apply excludes_progression (by omega : 1 < k) hfree hd (a := b)
    intro i hi
    obtain ⟨c, hc, heq⟩ := hterms i hi
    rwa [show b + i * d = c by omega]
  exact (Nat.cast_le.mpr hbound).trans (Nat.floor_le (by positivity))

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R2
