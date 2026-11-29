import OMAReductions.R_Erdos142_erdos_142_variants_lower_R50

/-! A translate cover turns an extremal progression-free set into a coloring.
The logarithmic cost of the cover is absorbed by a fourth-power color budget. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2

open Erdos142 Filter Real

/-- Cover an interval by translates of a nonempty subset. For the probabilistic
proof, a uniform shift in the range from zero to twice N minus one covers each
point with probability equal to the density divided by two. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → S.Nonempty →
    ∃ (q : ℕ) (shift : Fin q → ℕ), 0 < q ∧
      (q : ℝ) * S.card ≤ 8 * N * log N ∧
      ∀ x ∈ Finset.Icc 1 N, ∃ i : Fin q, ∃ y ∈ S, x + shift i = N + y

/-- A quantitative van der Waerden bound. The quasipolynomial density theorem
of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions, gives this
by applying its bound to a largest color class. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k % 4 = 2 ∨ k % 4 = 3 → ∀ᶠ N : ℕ in atTop,
    ∀ q : ℕ, (q : ℝ) ≤ (log N) ^ 4 → ∀ c : ℕ → Fin q,
      ∃ a d : ℕ, 0 < d ∧ ∀ j < k,
        a + j * d ∈ Finset.Icc 1 N ∧ c (a + j * d) = c a

lemma excludes_progression {S : Finset ℕ} {k a d : ℕ}
    (hS : (S : Set ℕ).IsAPOfLengthFree k) (hk : 1 < k) (hd : 0 < d)
    (h : ∀ j < k, a + j * d ∈ S) : False := by
  let T := (Finset.range k).image fun j => a + j * d
  have hinj : Function.Injective (fun j : ℕ => a + j * d) := by
    intro i j hij
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact h j (Finset.mem_range.mp hj)
  have hAP : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T]
  exact (not_le_of_gt hk) (by exact_mod_cast hS _ hsub hAP)

lemma extremizer (k N : ℕ) (hk : 1 < k) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
      (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let sizes : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have hne : sizes.Nonempty := by
    refine ⟨0, ∅, by simp, ?_, by simp⟩
    intro t ht hap
    have ht' : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
    have hpos : 0 < (k : ℕ∞) := by exact_mod_cast (show 0 < k by omega)
    exact (Set.not_isAPOfLength_empty hpos (ht' ▸ hap)).elim
  have hb : BddAbove sizes := by
    refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    exact (Finset.card_mono hS).trans_eq (Nat.card_Icc 1 N)
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hb
  exact ⟨S, hS, hfree, hcard⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R50.H2 := by
  classical
  intro cover ramsey
  refine ⟨1, zero_lt_one, ?_⟩
  intro k hk hres
  have hlog : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [cover, ramsey k hk hres, hlog.eventually_ge_atTop 8] with N hcover hmono hlarge
  change 8 ≤ log (N : ℝ) at hlarge
  have hpos : 0 < log (N : ℝ) := by linarith
  obtain ⟨S, hs, hfree, hcard⟩ := extremizer k N (by omega)
  rw [← hcard, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, rpow_natCast]
  apply (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
  by_contra! hbig
  have hSpos : 0 < S.card := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hbig
    exact (Nat.cast_nonneg N) |>.not_gt hbig
  obtain ⟨q, shift, hq, hsize, hcov⟩ := hcover S hs (Finset.card_pos.mp hSpos)
  have hbudget : (q : ℝ) ≤ (log N) ^ 4 := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hSpos : 0 < (S.card : ℝ))
    calc
      (q : ℝ) * S.card ≤ 8 * N * log N := hsize
      _ ≤ (S.card * log N ^ 2) * (log N ^ 2) := by
        calc
          8 * N * log N ≤ N * (log N ^ 2) := by
            nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hpos.le)
              (sub_nonneg.mpr hlarge)]
          _ ≤ _ := mul_le_mul_of_nonneg_right hbig.le (sq_nonneg _)
      _ = _ := by ring
  let c (x : ℕ) : Fin q :=
    if hx : x ∈ Finset.Icc 1 N then (hcov x hx).choose else ⟨0, hq⟩
  have hc (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      ∃ y ∈ S, x + shift (c x) = N + y := by
    simpa only [c, dif_pos hx] using (hcov x hx).choose_spec
  obtain ⟨a, d, hd, hAP⟩ := hmono q hbudget c
  have ha : a ∈ Finset.Icc 1 N := by simpa using (hAP 0 (by omega)).1
  obtain ⟨b, _, hb⟩ := hc a ha
  apply excludes_progression hfree (by omega) hd (a := b)
  intro j hj
  obtain ⟨hx, heq⟩ := hAP j hj
  obtain ⟨y, hy, hyEq⟩ := hc _ hx
  rw [heq] at hyEq
  have : b + j * d = y := by omega
  exact this ▸ hy

end OMA.R_Erdos142_erdos_142_variants_lower_R50_H2_R2
