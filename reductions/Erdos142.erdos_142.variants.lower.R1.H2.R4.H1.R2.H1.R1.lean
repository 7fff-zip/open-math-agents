import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2

/-! Color each point by a translate containing it. A monochromatic progression
then uses just one translate, so pulling it back preserves its common difference.
At dyadic scale m the palette has m^4 colors. Covering the interval costs one
factor of log N, leaving a cubic logarithmic saving in the cardinality bound.
The covering and coloring argument is adapted from lower.R1.H2.R2. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H1_R1

open Filter
open OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4

/-- The four-term van der Waerden bound at dyadic lengths. The fixed-length
Ramsey estimate in Quasipolynomial Bounds for Arithmetic Progressions gives
this scale because every fixed power of log m grows more slowly than m. -/
def H1 : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ color : ℕ → Fin (m ^ 4),
    ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ color (a + i * d) = color a

/-- The translate-cover lemma of lower.R1.H2.R2.H2. For independent uniform
shifts in [0, 2N), the stated inequality makes the expected number of
uncovered points less than one. -/
def H2 : Prop :=
  ∀ (N q : ℕ) (S : Finset ℕ), 0 < N → 0 < q → S ⊆ Finset.Icc 1 N →
    2 * (N : ℝ) * Real.log (N : ℝ) < (q : ℝ) * (S.card : ℝ) →
    ∃ shifts : Fin q → ℕ, ∀ x ∈ Finset.Icc 1 N,
      ∃ t : Fin q, ∃ b ∈ S, x + N = shifts t + b

lemma cover_forces_progression {N m : ℕ} {S : Finset ℕ} (hm : 0 < m)
    (hscale : 2 ^ m ≤ N)
    (hramsey : ∀ c : ℕ → Fin (m ^ 4), ∃ a d : ℕ, 0 < d ∧ ∀ i < 4,
      a + i * d ∈ Finset.Icc 1 (2 ^ m) ∧ c (a + i * d) = c a)
    (shifts : Fin (m ^ 4) → ℕ)
    (hcover : ∀ x ∈ Finset.Icc 1 N, ∃ t, ∃ b ∈ S, x + N = shifts t + b) :
    ¬ (S : Set ℕ).IsAPOfLengthFree 4 := by
  classical
  intro hfree
  let c (x : ℕ) : Fin (m ^ 4) :=
    if hx : x ∈ Finset.Icc 1 N then (hcover x hx).choose else ⟨0, by positivity⟩
  have covered (x : ℕ) (hx : x ∈ Finset.Icc 1 N) :
      ∃ b ∈ S, x + N = shifts (c x) + b := by
    simpa only [c, dif_pos hx] using (hcover x hx).choose_spec
  obtain ⟨a, d, hd, hterms⟩ := hramsey c
  have inside (i : ℕ) (hi : i < 4) : a + i * d ∈ Finset.Icc 1 N :=
    Finset.Icc_subset_Icc_right hscale (hterms i hi).1
  obtain ⟨b, _, hb⟩ := covered a (by simpa using inside 0 (by decide))
  apply no_positive_step (by decide : 1 < 4) hfree
  refine ⟨b, d, hd, fun i hi ↦ ?_⟩
  obtain ⟨y, hy, heq⟩ := covered _ (inside i hi)
  rw [(hterms i hi).2] at heq
  have : b + i * d = y := by omega
  change b + i * d ∈ S
  rw [this]
  exact hy

lemma dyadic_log_bound {N m : ℕ} (hN : 0 < N) (hm : 1 ≤ m) (hupper : N < 2 ^ (m + 1)) :
    Real.log (N : ℝ) ≤ 2 * m := by
  have hu : (N : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hupper.le
  have hlog := Real.log_le_log (Nat.cast_pos.mpr hN) hu
  rw [Real.log_pow] at hlog
  have htwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast at hlog
  nlinarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ (m : ℝ) + 1)]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2.H1 := by
  intro hramsey hcover
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hramsey
  refine ⟨32, 1, by norm_num, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ (m₀ + 1) : ℕ)] with N hN
  let m := Nat.log 2 N
  have hN2 : 1 < N := (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega : m₀ + 1 ≠ 0)).trans_le hN
  have hm : m₀ + 1 ≤ m := (Nat.le_log_iff_pow_le (by decide) (by omega : N ≠ 0)).2 hN
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN2)
  have hLm := dyadic_log_bound (by omega : 0 < N) (by omega : 1 ≤ m)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  obtain ⟨S, hS, hfree, hcard⟩ := extremizer (by decide : 1 < 4) N
  rw [← hcard, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast]
  by_contra! hlarge
  have hmass := (div_lt_iff₀ (pow_pos hL 3)).mp hlarge
  have hpow : Real.log (N : ℝ) ^ 4 ≤ (2 * (m : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hL.le hLm 4
  have hthreshold : 2 * (N : ℝ) * Real.log N < ((m ^ 4 : ℕ) : ℝ) * S.card := by
    push_cast
    nlinarith only [mul_lt_mul_of_pos_right hmass hL,
      mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg S.card : 0 ≤ (S.card : ℝ))]
  have hmpos : 0 < m := by omega
  obtain ⟨shifts, hs⟩ := hcover N (m ^ 4) S (by omega) (by positivity) hS hthreshold
  exact cover_forces_progression hmpos (Nat.pow_log_le_self 2 (by omega))
    (hm₀ m (by omega)) shifts hs hfree

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R4_H1_R2_H1_R1
