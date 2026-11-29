import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# How does the area affect the integral?

Source: https://mathoverflow.net/questions/389962
Credit: @marcusbuffett

The proposed two-sided comparison fails for a bounded open domain whose
closure has the origin on its boundary.
-/

open MeasureTheory Set

namespace OMA.S_mo_389962

def cube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i ∈ Ioo (0 : ℝ) 1}

noncomputable def J {n m : ℕ} (s : Fin n → ℕ) (p : Fin m → Fin n → ℕ)
    (c : ℕ) (d : Fin m → ℕ) (Ω : Set (Fin n → ℝ)) (r : ℝ) : ℝ :=
  ∫ x in Ω, |∏ j, x j ^ s j| / (r ^ c + ∑ i, |∏ j, x j ^ p i j| * r ^ d i)

def Comparable (f g : ℝ → ℝ) : Prop :=
  ∃ a b δ : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ ∧
    ∀ r, 0 < r → r < δ → 0 < a * f r ∧ a * f r ≤ g r ∧ g r ≤ b * f r

theorem main :
    ¬ ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ (s : Fin n → ℕ) (p : Fin m → Fin n → ℕ) (c : ℕ) (d : Fin m → ℕ)
        (Ω : Set (Fin n → ℝ)),
        IsOpen Ω → Bornology.IsBounded Ω → (0 : Fin n → ℝ) ∈ frontier (closure Ω) →
        Comparable (J s p c d Ω) (J s p c d (cube n)) := by
  sorry

end OMA.S_mo_389962
