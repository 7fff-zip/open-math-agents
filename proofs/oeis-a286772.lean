import OMAStatements.S_oeis_a286772
-- Shortest-proof record: 1843 significant characters, versus 2586 on main.
-- The same already checked Lean proof, shortened relative to the merged version.
import Mathlib

namespace MSL_GFFull
open PowerSeries
private theorem coeff_lags (a : ℕ → ℤ) (S : Finset ℕ) (p : ℕ → ℤ) (n : ℕ) :
    coeff n (((∑ i ∈ S, C (p i) * X ^ i) : ℤ⟦X⟧) * mk a) =
      ∑ i ∈ S, p i * (if i ≤ n then a (n-i) else 0) := by
  rw [Finset.sum_mul]
  simp only [map_sum, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_mk]

-- Turn all integer constants into constant power series, for symbolic GF
-- coefficients at nonzero exponents (do not leave them as opaque casts).
theorem coeff_intCast (n : ℕ) (c : ℤ) :
    (coeff n) (c : ℤ⟦X⟧) = if n = 0 then c else 0 := by
  have hc : (C c : ℤ⟦X⟧) = (c : ℤ⟦X⟧) :=
    map_intCast (PowerSeries.C : ℤ →+* ℤ⟦X⟧) c
  rw [←hc]
  exact PowerSeries.coeff_C n c
end MSL_GFFull

open PowerSeries
namespace MSL_GFTarget_oeis_a286772
def denCoeff : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -5
  | 3 => 0
  | 4 => 4
  | _ => 0

def numCoeff : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => -5
  | 3 => 4
  | 4 => 5
  | 5 => 0
  | 6 => -4
  | _ => 0

end MSL_GFTarget_oeis_a286772

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a286772.main) := by
  rintro ⟨hrec, hgf⟩
  let A : ℕ → ℤ := fun n => (OMA.S_oeis_a286772.a n : ℤ)
  let D : ℕ → ℤ := MSL_GFTarget_oeis_a286772.denCoeff
  let N : ℕ → ℤ := MSL_GFTarget_oeis_a286772.numCoeff
  have hden : (((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) : ℤ⟦X⟧) =
      (∑ i ∈ Finset.range 5, C (D i) * X ^ i) := by
    simp [D, MSL_GFTarget_oeis_a286772.denCoeff, Finset.sum_range_succ]
    ring
  have hnum_poly : ((1 + 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 - 4 * X ^ 6 : PowerSeries ℤ)) =
      (∑ i ∈ Finset.range 7, C (N i) * X ^ i) := by
    simp [N, MSL_GFTarget_oeis_a286772.numCoeff, Finset.sum_range_succ]
    ring
  have hnum : coeff 6 ((1 + 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 - 4 * X ^ 6 : PowerSeries ℤ)) = (-4 : ℤ) := by
    rw [hnum_poly]
    simp only [map_sum, coeff_C_mul, coeff_X_pow]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
          N, MSL_GFTarget_oeis_a286772.numCoeff]
    all_goals (simp)
  have hgf' :
      ((∑ i ∈ Finset.range 5, C (D i) * X ^ i) : ℤ⟦X⟧) * mk A = ((1 + 2 * X - 5 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4 - 4 * X ^ 6 : PowerSeries ℤ)) := by
    rw [← hden]
    simpa only [A, mul_comm] using hgf
  have hcoeff := congrArg (coeff 6) hgf'
  rw [MSL_GFFull.coeff_lags, hnum] at hcoeff
  simp [D, MSL_GFTarget_oeis_a286772.denCoeff, Finset.sum_range_succ] at hcoeff
  have hr := hrec 6 (by norm_num)
  dsimp only [A] at hcoeff
  norm_num at hr hcoeff
  omega

