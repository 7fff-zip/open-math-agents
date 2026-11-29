import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50

/-! A cover by translates turns an extremal progression-free set into a
coloring of the interval. The loss of one logarithm in the covering number
leaves enough room to obtain a squared-logarithm density bound. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2

open Erdos142 Filter Real

/-- Cover the interval by translates of a finite set. Sampling shifts from
the interval of length 2N gives every point a hit probability of |A|/(2N).
The offset N allows both directions of translation using natural numbers. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → A.Nonempty →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) * A.card ≤ 4 * N * (1 + log (N : ℝ)) ∧
      ∃ shift : Fin m → ℕ, ∀ x < N, ∃ j : Fin m, ∃ b ∈ A, x + shift j = N + b

/-- The multicolor van der Waerden estimate at a polylogarithmic number
of colors. It follows from the quasipolynomial coloring threshold in
section 1.4 of Quasipolynomial Bounds for Arithmetic Progressions. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 4 = 0 ∨ k % 4 = 1 → ∀ᶠ N : ℕ in atTop,
    ∀ m : ℕ, 0 < m → (m : ℝ) ≤ log (N : ℝ) ^ 4 → ∀ color : ℕ → Fin m,
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d < N ∧ color (a + i * d) = color a

lemma extremizer {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let C : Set ℕ := {Finset.card A | (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree k)}
  have hempty : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have h : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast (by omega : 0 < k)) (h ▸ hAP)).elim
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro m ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hfree, hcard⟩ := Nat.sSup_mem ⟨0, hempty⟩ hb
  exact ⟨A, hA, hfree, hcard⟩

lemma forbidden_progression {A : Finset ℕ} {k a d : ℕ} (hk : 1 < k)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hd : 0 < d)
    (hterms : ∀ i < k, a + i * d ∈ A) : False := by
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hinj : Function.Injective f := fun i j h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hAP : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T, f]
  exact (show (1 : ℕ∞) < (k : ℕ∞) by exact_mod_cast hk).not_ge (hfree T hsub hAP)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50.H1 := by
  classical
  intro cover mono
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [mono k hk hres, hlog.eventually_ge_atTop 8] with N hmono hlarge
  let L := log (N : ℝ)
  change 8 ≤ L at hlarge
  rw [show (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  obtain ⟨A, hA, hfree, hcard⟩ := extremizer (by omega : 1 < k) N
  rw [← hcard]
  change (A.card : ℝ) ≤ N / L ^ 2
  by_contra! hbig
  have hL : 0 < L := by linarith
  have hdense := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hbig
  have hpos : (0 : ℝ) < A.card :=
    lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg N) (sq_nonneg L)) hbig
  obtain ⟨m, hm, hbudget, s, hs⟩ :=
    cover N A hA (Finset.card_pos.mp (by exact_mod_cast hpos))
  have hcost : 4 * (1 + L) ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 4)]
  have hmL : (m : ℝ) ≤ L ^ 4 := by
    apply le_of_mul_le_mul_right _ hpos
    calc
      (m : ℝ) * A.card ≤ 4 * N * (1 + L) := hbudget
      _ ≤ N * L ^ 2 := by linarith only [mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg N)]
      _ ≤ ((A.card : ℝ) * L ^ 2) * L ^ 2 :=
        mul_le_mul_of_nonneg_right hdense.le (sq_nonneg L)
      _ = L ^ 4 * A.card := by ring
  let color (x : ℕ) : Fin m := if hx : x < N then (hs x hx).choose else ⟨0, hm⟩
  have hhit (x : ℕ) (hx : x < N) : ∃ b ∈ A, x + s (color x) = N + b := by
    simpa [color, hx] using (hs x hx).choose_spec
  obtain ⟨a, d, hd, hseq⟩ := hmono m hm hmL color
  have ha : a < N := by simpa using (hseq 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := hhit a ha
  apply forbidden_progression (by omega : 1 < k) hfree hd (a := b)
  intro i hi
  obtain ⟨hin, hcolor⟩ := hseq i hi
  obtain ⟨c, hc, he⟩ := hhit _ hin
  rw [hcolor] at he
  rwa [show b + i * d = c by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H1_R2
