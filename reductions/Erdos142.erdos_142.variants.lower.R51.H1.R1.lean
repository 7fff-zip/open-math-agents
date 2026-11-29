import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51

/-! A partial colouring suffices for the extremal estimate. Colour each covered
point by a translate containing it. A monochromatic progression then translates
back into the original set. Powers of five suffice because a longer progression
contains one of each shorter positive length. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1

open Erdos142 Filter Real

/-- A partial cover by translates. Each point of the cover can use its translate index
as a colour. The greedy averaging proof also appears in the proof of R3.H2.R15.H1. -/
def H1 : Prop :=
  ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → S ⊆ Finset.Icc 1 N → 2 * N ≤ q * S.card →
    ∃ (s t : Fin q → ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N ∧ N ≤ 2 * A.card ∧
      ∀ x ∈ A, ∃ j : Fin q, ∃ b ∈ S, x + s j = b + t j

/-- A partial van der Waerden bound, tested only at progression lengths that are
powers of five. The large-interval threshold may depend on the length. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ j : ℕ, 0 < j → ∀ᶠ N : ℕ in atTop,
    ∀ (c : ℕ → Fin ⌈2 * log (N : ℝ) ^ (1 + ε)⌉₊) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 N → N ≤ 2 * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < 5 ^ j, a + i * d ∈ A ∧ c (a + i * d) = c a

/-- A k-AP-free set T ⊆ [1, N] satisfies q |T| < 2N whenever
every colouring of half of [1, N] with q colours has a monochromatic k-AP. -/
lemma card_lt_of_ramsey (hcov : H1) {k N q : ℕ} (hk : 1 ≤ k) (hN : 0 < N) {T : Finset ℕ}
    (hT : T ⊆ Finset.Icc 1 N) (hfree : ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ T)
    (hram : ∀ (c : ℕ → Fin q) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → N ≤ 2 * A.card →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A ∧ c (a + i * d) = c a) :
    q * T.card < 2 * N := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨s, t, A, hA, hAN, hAc⟩ := hcov N q T hN hT hge
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, zero_mul] at hge; omega
    · exact h
  let c : ℕ → Fin q := fun x =>
    if h : ∃ j : Fin q, ∃ b ∈ T, x + s j = b + t j then h.choose else ⟨0, hqpos⟩
  obtain ⟨a, d, hd, hmono⟩ := hram c A hA hAN
  have hspec : ∀ i < k, ∃ b ∈ T, a + i * d + s (c a) = b + t (c a) := by
    intro i hi
    have hx := hAc _ (hmono i hi).1
    have h1 : c (a + i * d) = hx.choose := by simp only [c, dif_pos hx]
    rw [← (hmono i hi).2, h1]
    exact hx.choose_spec
  obtain ⟨b0, -, h0⟩ := hspec 0 hk
  apply hfree
  refine ⟨a + s (c a) - t (c a), d, hd, fun i hi => ?_⟩
  obtain ⟨b, hb, hbe⟩ := hspec i hi
  have h0' : a + s (c a) = b0 + t (c a) := by simpa using h0
  have : a + s (c a) - t (c a) + i * d = b := by
    generalize i * d = e at hbe ⊢
    omega
  rw [this]
  exact hb

lemma no_progression {S : Finset ℕ} {k : ℕ} (hk : 1 < k)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  rintro ⟨a, d, hd, hterms⟩
  let f (i : ℕ) := a + i * d
  let T := (Finset.range k).image f
  have hinj : Function.Injective f := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hinj]
  have hsub : (T : Set ℕ) ⊆ S := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact hterms i (Finset.mem_range.mp hi)
  have hap : (T : Set ℕ).IsAPOfLength k := by
    refine ⟨a, d, by simp [hcard], ?_⟩
    ext x
    simp [T, f]
  exact (show (1 : ℕ∞) < k by exact_mod_cast hk).not_ge (hf _ hsub hap)

lemma extremizer {k : ℕ} (hk : 0 < k) (N : ℕ) :
    ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N, ∃ _ : (S : Set ℕ).IsAPOfLengthFree k,
      S.card = r k N := by
  apply Nat.sSup_mem (s := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Finset.Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m})
  · refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT hAP
    have he : T = ∅ := Set.eq_empty_of_subset_empty (by simpa using hT)
    subst T
    exact (Set.not_isAPOfLength_empty (by exact_mod_cast hk) hAP).elim
  · refine ⟨N, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R51.H1 := by
  rintro hcov ⟨ε, hε, hram⟩
  refine ⟨ε, hε, ?_⟩
  intro k hk _
  filter_upwards [hram k (by omega), eventually_gt_atTop (1 : ℕ)] with N hN hlarge
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (by omega : 0 < k) N
  let q := ⌈2 * log (N : ℝ) ^ (1 + ε)⌉₊
  have hlt : q * S.card < 2 * N := by
    apply card_lt_of_ramsey hcov (by omega : 1 ≤ k) (by omega) hS
      (no_progression (by omega) hfree)
    intro c A hA hhalf
    obtain ⟨a, d, hd, hterms⟩ := hN c A hA hhalf
    exact ⟨a, d, hd, fun i hi => hterms i (hi.trans (Nat.lt_pow_self (by decide : 1 < 5)))⟩
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hlarge)
  apply (le_div_iff₀ (rpow_pos_of_pos hlog _)).mpr
  rw [← hcard]
  have hscale : 2 * log (N : ℝ) ^ (1 + ε) ≤ (q : ℝ) := Nat.le_ceil _
  have hprod := mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg S.card)
  have hbound : (q : ℝ) * S.card < 2 * N := by exact_mod_cast hlt
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R51_H1_R1
