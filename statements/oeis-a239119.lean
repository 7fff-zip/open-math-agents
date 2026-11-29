import Mathlib

/-!
# OEIS A239119: ballot sequences of length n with exactly 8 fixed points

Source: https://oeis.org/A239119
Credit: Sudharsan Rajendiran

A239119(n) is the number of ballot sequences of length n with exactly 8 fixed points (column k = 8
of A238802); equivalently the number of standard Young tableaux with n cells whose first column
contains 1, 2, ..., 8 but not 9.

Vaclav Kotesovec conjectured (Mar 2014) that column k of A238802 is asymptotic to
`sqrt(2)/(2(k+1)(k-1)!) * exp(sqrt(n) - n/2 - 1/4) * n^(n/2) * (1 + 7/(24 sqrt(n)))`; for this
column (k = 8) this is the formula `a(n) ~ sqrt(2)/90720 * exp(sqrt(n) - n/2 - 1/4) * n^(n/2) *
(1 + 7/(24 sqrt(n)))` given in the entry. We state this sequence-specific case.

Formalization conventions: a ballot sequence of length n is `w : Fin n → Fin n` (value `j` stands
for row `j+1`) such that in every prefix the number of entries equal to `j+1` is at most the number
equal to `j`; a fixed point is a position `i` (0-based) with `w i = i`. As the correction factor
`1 + 7/(24 sqrt n)` is irrelevant for a bare `~`, we read the claim as the second-order expansion
`a(n) / M(n) = 1 + 7/(24 sqrt n) + o(1/sqrt n)`, where `M(n)` is the main term; this implies
`a(n) ~ M(n)`.
-/

namespace OMA.S_oeis_a239119

/-- `w : Fin n → Fin n` is a ballot sequence: in every prefix of length `m`, the letter `j+1`
occurs at most as often as the letter `j`. -/
def IsBallot (n : ℕ) (w : Fin n → Fin n) : Prop :=
  ∀ m ∈ Finset.range (n + 1), ∀ j ∈ Finset.range n,
    (Finset.univ.filter fun i : Fin n => i.val < m ∧ (w i).val = j + 1).card ≤
      (Finset.univ.filter fun i : Fin n => i.val < m ∧ (w i).val = j).card

instance (n : ℕ) (w : Fin n → Fin n) : Decidable (IsBallot n w) := by
  unfold IsBallot; infer_instance

/-- A239119(n): the number of ballot sequences of length `n` with exactly 8 fixed points. -/
def a (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Fin n =>
    IsBallot n w ∧ (Finset.univ.filter fun i : Fin n => (w i).val = i.val).card = 8).card

/-- The main term `sqrt(2)/90720 * exp(sqrt(n) - n/2 - 1/4) * n^(n/2)`. -/
noncomputable def M (n : ℕ) : ℝ :=
  Real.sqrt 2 / 90720 * Real.exp (Real.sqrt n - (n : ℝ) / 2 - 1 / 4) * (n : ℝ) ^ ((n : ℝ) / 2)

theorem main :
    Asymptotics.IsLittleO Filter.atTop
      (fun n : ℕ => (a n : ℝ) / M n - 1 - 7 / (24 * Real.sqrt n))
      (fun n : ℕ => 1 / Real.sqrt n) := by
  sorry

end OMA.S_oeis_a239119
