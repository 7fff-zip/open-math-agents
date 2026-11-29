import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41

/-!
A covering by translates turns a monochromatic progression into a progression
in A. For the coloring estimate it suffices to specialize
the van der Waerden bound (1.3) in Quasipolynomial Bounds for Arithmetic Progressions
to length ten. The first k terms then work simultaneously for all k from three to ten.

Credit: @bennybuoy
-/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2

open Erdos142 Filter Real

/-- A ten-term van der Waerden bound with a growing number of colors. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ q : ℕ, (q : ℝ) ≤ (log (N : ℝ)) ^ 4 →
    ∀ c : ℕ → Fin q, ∃ a d : ℕ, 1 ≤ a ∧ 0 < d ∧ a + 9 * d ≤ N ∧
      ∀ i < 10, c (a + i * d) = c a

/-- Cover the interval by translates of A, assigning a covering translate to each point.
A random shift from a range of size 2N covers each point with probability |A|/(2N). -/
def H2 : Prop :=
  ∀ N q : ℕ, 0 < N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * (1 + log (N : ℝ)) ≤ (q : ℝ) * A.card →
    ∃ (c : ℕ → Fin q) (s : Fin q → ℕ), ∀ x ∈ Finset.Icc 1 N,
      ∃ y ∈ A, y + N = x + s (c x)

lemma exists_extremal {k : ℕ} (hk : 1 < k) (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ (A : Set ℕ).IsAPOfLengthFree k ∧
      A.card = r k N := by
  let C : Set ℕ := {m | ∃ A : Finset ℕ, ∃ _ : A ⊆ Finset.Icc 1 N,
    ∃ _ : (A : Set ℕ).IsAPOfLengthFree k, A.card = m}
  have hpos : (0 : ℕ∞) < k := by exact_mod_cast (show 0 < k by omega)
  have hzero : 0 ∈ C := by
    refine ⟨∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    exact (Set.not_isAPOfLength_empty hpos (he ▸ hAP)).elim
  have hb : BddAbove C := by
    refine ⟨N, ?_⟩
    rintro m ⟨A, hA, _, rfl⟩
    simpa using Finset.card_le_card hA
  obtain ⟨A, hA, hf, hc⟩ := Nat.sSup_mem ⟨0, hzero⟩ hb
  exact ⟨A, hA, hf, hc⟩

lemma excludes_progression {A : Finset ℕ} {k a d : ℕ} (hk : 1 < k) (hd : 0 < d)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) (hterms : ∀ i < k, a + i * d ∈ A) :
    False := by
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
  have hset : (T : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
    ext x
    simp [T, f]
  have hsub : (T : Set ℕ) ⊆ A := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hk' : (1 : ℕ∞) < k := by exact_mod_cast hk
  exact hk'.not_ge (hfree _ hsub ⟨a, d, by simp [hcard], hset⟩)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R41.H1 := by
  intro hcolor hcover
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hk10
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hcolor, ht.eventually (eventually_ge_atTop (5 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with N hmono hlog hN
  let L := log (N : ℝ)
  change 5 ≤ L at hlog
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
  change (r k N : ℝ) ≤ N / L ^ 2
  obtain ⟨A, hA, hfree, hext⟩ := exists_extremal (by omega : 1 < k) N
  rw [← hext]
  by_contra! hlarge
  have hL : 0 < L := by linarith
  have hsize : (N : ℝ) < A.card * L ^ 2 := (div_lt_iff₀ (by positivity)).mp hlarge
  let q := ⌈4 * L ^ 3⌉₊
  have hqlo : 4 * L ^ 3 ≤ (q : ℝ) := Nat.le_ceil _
  have hqhi : (q : ℝ) ≤ L ^ 4 := by
    have hone : 1 ≤ L ^ 3 := one_le_pow₀ (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ L ^ 3)
    have hceil : (q : ℝ) < 4 * L ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [hone, hceil, hmul]
  have hbudget : 2 * (N : ℝ) * (1 + L) ≤ (q : ℝ) * A.card := calc
    2 * (N : ℝ) * (1 + L) ≤ 4 * L * N := by
      have := mul_le_mul_of_nonneg_right (show 1 ≤ L by linarith) (by positivity : 0 ≤ (N : ℝ))
      linarith
    _ ≤ 4 * L * (A.card * L ^ 2) := mul_le_mul_of_nonneg_left hsize.le (by positivity)
    _ = (4 * L ^ 3) * A.card := by ring
    _ ≤ (q : ℝ) * A.card := by gcongr
  obtain ⟨c, s, hcs⟩ := hcover N q hN A hA hbudget
  obtain ⟨a, d, ha, hd, hend, hmon⟩ := hmono q hqhi c
  obtain ⟨b, _, hb⟩ := hcs a (Finset.mem_Icc.mpr ⟨ha, by omega⟩)
  apply excludes_progression (by omega : 1 < k) hd hfree (a := b)
  intro i hi
  have hi9 : i ≤ 9 := by omega
  have hstep := Nat.mul_le_mul_right d hi9
  obtain ⟨y, hy, he⟩ := hcs (a + i * d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [hmon i (by omega)] at he
  rwa [show b + i * d = y by omega]

end OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R2
