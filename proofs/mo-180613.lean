import OMAStatements.S_mo_180613
import Mathlib

namespace OMA.P180613

open MeasureTheory

theorem bounded_case {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (T : Ω → ℕ∞) (N : ℕ)
    (hX : Supermartingale X ℱ μ) (hT : IsStoppingTime ℱ T) (hTN : ∀ ω, T ω ≤ N) :
    ∫ ω, |stoppedValue X T ω| ∂μ ≤
      ∫ ω, |X 0 ω| ∂μ + 2 * ∫ ω, |X N ω| ∂μ := by
  have hneg : Submartingale (-X) ℱ μ := hX.neg
  have hY : Submartingale ((-X)⁺) ℱ μ := hneg.pos
  have hint : ∀ n, Integrable (X n) μ := hX.integrable
  have hXT : Integrable (stoppedValue X T) μ := integrable_stoppedValue ℕ hT hint hTN
  have hYT : Integrable (stoppedValue ((-X)⁺) T) μ :=
    integrable_stoppedValue ℕ hT hY.integrable hTN
  -- optional stopping for -X between 0 and T
  have h1 := hneg.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) hT
    (fun ω => bot_le) hTN
  -- optional stopping for (-X)⁺ between T and N
  have h2 := hY.expected_stoppedValue_mono hT (isStoppingTime_const ℱ N) hTN
    (fun ω => le_rfl)
  rw [stoppedValue_const] at h1 h2
  have e1 : stoppedValue (-X) T = -stoppedValue X T := rfl
  rw [e1] at h1
  simp only [Pi.neg_apply, integral_neg] at h1
  -- pointwise |x| = x + 2 x⁻
  have hpt : ∀ ω, |stoppedValue X T ω| =
      stoppedValue X T ω + 2 * stoppedValue ((-X)⁺) T ω := by
    intro ω
    show |stoppedValue X T ω| = stoppedValue X T ω + 2 * max (-stoppedValue X T ω) 0
    rcases le_total 0 (stoppedValue X T ω) with h | h
    · rw [abs_of_nonneg h, max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos h, max_eq_left (by linarith)]; ring
  have hptN : ∀ ω, ((-X)⁺) N ω ≤ |X N ω| := by
    intro ω
    show max (-X N ω) 0 ≤ |X N ω|
    exact max_le (neg_le_abs _) (abs_nonneg _)
  calc ∫ ω, |stoppedValue X T ω| ∂μ
      = ∫ ω, stoppedValue X T ω ∂μ + 2 * ∫ ω, stoppedValue ((-X)⁺) T ω ∂μ := by
        simp_rw [hpt]
        rw [integral_add hXT (hYT.const_mul 2), integral_const_mul]
    _ ≤ ∫ ω, X 0 ω ∂μ + 2 * ∫ ω, ((-X)⁺) N ω ∂μ := by
        have : ∫ ω, stoppedValue X T ω ∂μ ≤ ∫ ω, X 0 ω ∂μ := by linarith
        linarith
    _ ≤ ∫ ω, |X 0 ω| ∂μ + 2 * ∫ ω, |X N ω| ∂μ := by
        have a : ∫ ω, X 0 ω ∂μ ≤ ∫ ω, |X 0 ω| ∂μ :=
          integral_mono (hint 0) (hint 0).abs (fun ω => le_abs_self _)
        have b : ∫ ω, ((-X)⁺) N ω ∂μ ≤ ∫ ω, |X N ω| ∂μ :=
          integral_mono (hY.integrable N) (hint N).abs hptN
        linarith

end OMA.P180613

open MeasureTheory OMA.P180613 in
theorem OMA.solution : type_of% @OMA.S_mo_180613.main := by
  intro Ω m0 μ _ ℱ X T N hX hT hTN
  set T' : Ω → ℕ∞ := fun ω => min (T ω) N with hT'
  have hT'st : IsStoppingTime ℱ T' := hT.min_const N
  have hT'N : ∀ ω, T' ω ≤ N := fun ω => min_le_right _ _
  have hae : (fun ω => |stoppedValue X T ω|) =ᵐ[μ] (fun ω => |stoppedValue X T' ω|) := by
    filter_upwards [hTN] with ω hω
    simp only [stoppedValue, hT', min_eq_left hω]
  rw [integral_congr_ae hae]
  refine (bounded_case μ ℱ X T' N hX hT'st hT'N).trans ?_
  set M := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
    (fun n => ∫ ω, |X n ω| ∂μ)
  have h0 : ∫ ω, |X 0 ω| ∂μ ≤ M :=
    Finset.le_sup' (fun n => ∫ ω, |X n ω| ∂μ) (Finset.mem_range.2 (Nat.succ_pos N))
  have hN : ∫ ω, |X N ω| ∂μ ≤ M :=
    Finset.le_sup' (fun n => ∫ ω, |X n ω| ∂μ) (Finset.mem_range.2 (Nat.lt_succ_self N))
  linarith
