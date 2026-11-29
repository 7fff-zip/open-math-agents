import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1

/-!
Localize the progression counts to a shorter dyadic interval. On a window
with no longer progression we only need an extremal bound for the number
of shorter progressions. The cost of the other windows is controlled by
their expected number of longer progressions.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1

open Finset Real Filter

/-- Packing of shorter progressions in a set avoiding the next length.
Theorem 1.1 of Quasipolynomial Bounds for Arithmetic Progressions gives
the density saving for B. Each initial term accounts for at most the
interval length in possible differences, and shrinking c absorbs constants. -/
def H1 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ B : Finset ℕ, B ⊆ Icc 1 (2 ^ n) →
      (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      (((B ×ˢ Icc 1 (2 ^ n)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ B).card : ℝ) ≤
          (2 : ℝ) ^ (2 * n) * exp (-(n : ℝ) ^ c)

/-- Finite affine sampling. A bound A for shorter-progression density on
every locally progression-free set transfers to the large interval, with
an error proportional to the number of longer progressions. One can sample
an affine copy modulo a prime between twice and four times the large scale.
A local progression of length at least three in the preimage then lifts to
a monotone progression in the original interval, in either orientation.
Writing L for the window length, each local start-step pair therefore sees
either orientation of every global progression with equal probability.
There are on the order of L squared such local pairs for fixed j. On a
window containing a longer progression, bound the shorter count by L
squared times the longer count. On every other window, use A * L squared. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∃ C : ℝ, 1 ≤ C ∧
    ∀ n m : ℕ, j ≤ n → n ≤ m → ∀ A : ℝ, 0 ≤ A →
    (∀ B : Finset ℕ, B ⊆ Icc 1 (2 ^ n) →
      (∀ a d : ℕ, 0 < d → ¬ ∀ i ≤ j, a + i * d ∈ B) →
      (((B ×ˢ Icc 1 (2 ^ n)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ B).card : ℝ) ≤ (2 : ℝ) ^ (2 * n) * A) →
    ∀ S : Finset ℕ, S ⊆ Icc 1 (2 ^ m) →
      let starts := (S ×ˢ Icc 1 (2 ^ m)).filter fun p =>
        ∀ i ∈ range j, p.1 + i * p.2 ∈ S
      (starts.card : ℝ) ≤ C * ((2 : ℝ) ^ (2 * m) * A +
        (2 : ℝ) ^ (2 * n) * ((starts.filter fun p => p.1 + j * p.2 ∈ S).card : ℝ))

lemma power_comparison (K ε a b : ℝ) (hε : 0 < ε) (hab : a < b) :
    ∀ᶠ m : ℕ in atTop, K * (m : ℝ) ^ a ≤ ε * (m : ℝ) ^ b := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (b - a)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (K / ε), eventually_ge_atTop 1] with m hm h1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast h1
  have split : (m : ℝ) ^ b = (m : ℝ) ^ a * (m : ℝ) ^ (b - a) := by
    rw [← rpow_add hm0]
    congr 1
    ring
  rw [split]
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hm) (rpow_nonneg hm0.le a)
  linarith

/-- At the window exponent n near m^t, both terms in the sampling bound
are at most one quarter of the assumed shorter-progression density. -/
lemma choose_window (j : ℕ) (η c C : ℝ) (hη : 0 < η) (hc : 0 < c)
    (hC : 1 ≤ C) (L : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ m : ℕ in atTop, ∃ n : ℕ, j ≤ n ∧ L ≤ n ∧ n ≤ m ∧
      C * exp (-(n : ℝ) ^ c) ≤ exp (-(m : ℝ) ^ β) / 4 ∧
      C * (2 : ℝ) ^ (2 * n) * exp (-(m : ℝ) ^ η) ≤ exp (-(m : ℝ) ^ β) / 4 := by
  let t := min η 1 / 2
  have ht : 0 < t := by exact div_pos (lt_min hη one_pos) (by norm_num)
  have htη : t < η := by dsimp [t]; linarith [min_le_left η (1 : ℝ)]
  have ht1 : t < 1 := by dsimp [t]; linarith [min_le_right η (1 : ℝ)]
  let β := min (t * c) t / 2
  have hβ : 0 < β := div_pos (lt_min (mul_pos ht hc) ht) (by norm_num)
  have hβc : β < t * c := by dsimp [β]; linarith [min_le_left (t*c) t, mul_pos ht hc]
  have hβη : β < η := by dsimp [β]; linarith [min_le_right (t*c) t]
  have hC0 : 0 < 4 * C := by linarith
  have htend : Tendsto (fun m : ℕ => (m : ℝ) ^ t) atTop atTop :=
    (tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop
  refine ⟨β, hβ, ?_⟩
  filter_upwards [htend.eventually_ge_atTop (max j L : ℕ),
    power_comparison 1 1 t 1 one_pos ht1,
    power_comparison (log (4*C)) (1/2) 0 (t*c) (by norm_num) (mul_pos ht hc),
    power_comparison 1 (1/2) β (t*c) (by norm_num) hβc,
    power_comparison (log (4*C) + 2 * log 2) (1/3) 0 η (by norm_num) hη,
    power_comparison (2 * log 2) (1/3) t η (by norm_num) htη,
    power_comparison 1 (1/3) β η (by norm_num) hβη] with m hlarge hsmall h₁ h₂ h₃ h₄ h₅
  simp only [rpow_zero, rpow_one, mul_one, one_mul] at hsmall h₁ h₂ h₃ h₅
  let n := ⌈(m : ℝ) ^ t⌉₊
  have hn : (m : ℝ) ^ t ≤ (n : ℝ) := Nat.le_ceil _
  have hu : (n : ℝ) < (m : ℝ) ^ t + 1 := Nat.ceil_lt_add_one (rpow_nonneg (by positivity) _)
  have hmax : max j L ≤ n := by exact_mod_cast hlarge.trans hn
  refine ⟨n, (le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax,
    Nat.ceil_le.mpr hsmall, ?_, ?_⟩
  · have hp := rpow_le_rpow (rpow_nonneg (Nat.cast_nonneg m) t) hn hc.le
    rw [← rpow_mul (Nat.cast_nonneg m)] at hp
    have he : exp (log (4*C) + -((n : ℝ) ^ c)) ≤ exp (-(m : ℝ) ^ β) :=
      exp_le_exp.mpr (by linarith)
    rw [exp_add, exp_log hC0] at he
    linarith
  · have hlog : 0 < log 2 := log_pos (by norm_num)
    have hexp : exp (log (4*C) + (2 * (n : ℝ)) * log 2 + -((m : ℝ) ^ η))
        ≤ exp (-(m : ℝ) ^ β) := exp_le_exp.mpr (by
      linarith [mul_lt_mul_of_pos_right hu hlog])
    have hpow : exp ((2 * (n : ℝ)) * log 2) = (2 : ℝ) ^ (2 * n) := by
      have hn2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by norm_cast
      rw [← hn2, exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [exp_add, exp_add, exp_log hC0, hpow] at hexp
    linarith

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1.H2 := by
  intro packing sampling j hj η hη
  obtain ⟨c, hc, hpack⟩ := packing j hj
  obtain ⟨L, hL⟩ := eventually_atTop.1 hpack
  obtain ⟨C, hC, hsample⟩ := sampling j hj
  obtain ⟨β, hβ, hwindow⟩ := choose_window j η c C hη hc hC L
  obtain ⟨M, hM⟩ := eventually_atTop.1 hwindow
  refine ⟨β, hβ, M, ?_⟩
  intro m hm S hS pairs starts hrich
  obtain ⟨n, hjn, hLn, hnm, hlocal, herr⟩ := hM m hm
  have h := hsample n m hjn hnm _ (exp_pos _).le (hL n hLn) S hS
  change (starts.card : ℝ) ≤ C * ((2 : ℝ) ^ (2*m) * exp (-(n : ℝ) ^ c) +
    (2 : ℝ) ^ (2*n) * ((starts.filter fun p => p.1 + j*p.2 ∈ S).card : ℝ)) at h
  by_contra! hfew
  have hcoeff : 0 < C * (2 : ℝ) ^ (2*n) := mul_pos (by linarith) (by positivity)
  have hN : 0 < (2 : ℝ) ^ (2*m) := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hlocal hN.le
  have h₂ := mul_le_mul_of_nonneg_left herr hN.le
  have h₃ := mul_lt_mul_of_pos_left hfew hcoeff
  linarith [mul_pos hN (exp_pos (-(m : ℝ) ^ β))]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R1
