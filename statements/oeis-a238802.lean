import Mathlib

/-!
# OEIS A238802: standard Young tableaux by initial run 1,2,...,k in the first column

Source: https://oeis.org/A238802
Credit: Sudharsan Rajendiran

T(n,k) (n ≥ 0, 0 ≤ k ≤ n) is the number of standard Young tableaux with n cells where k is the
length of the maximal consecutive sequence 1,2,...,k in the first column; equivalently (as noted in
the entry) the number of ballot sequences of length n with exactly k fixed points.

Vaclav Kotesovec conjectured (Mar 08 2014) that, for every fixed k, column k is asymptotic to
`sqrt(2)/(2(k+1)(k-1)!) * exp(sqrt(n) - n/2 - 1/4) * n^(n/2) * (1 + 7/(24 sqrt(n)))`
(checked for all k ≤ 10). Since `(k-1)!` appears, we state it for every `k ≥ 1`.

Formalization conventions: we use the ballot-sequence description. A ballot sequence of length n is
`w : Fin n → Fin n` (value `j` stands for row `j+1`) such that in every prefix the number of entries
equal to `j+1` is at most the number equal to `j`; a fixed point is a position `i` (0-based) with
`w i = i` (i.e. the 1-based letter equals the 1-based position). As the correction factor
`1 + 7/(24 sqrt n)` is irrelevant for a bare `~`, we read the claim as the second-order expansion
`T(n,k) / M_k(n) = 1 + 7/(24 sqrt n) + o(1/sqrt n)`, where `M_k(n)` is the main term; this implies
`T(n,k) ~ M_k(n)`.
-/

namespace OMA.S_oeis_a238802

/-- `w : Fin n → Fin n` is a ballot sequence: in every prefix of length `m`, the letter `j+1`
occurs at most as often as the letter `j`. -/
def IsBallot (n : ℕ) (w : Fin n → Fin n) : Prop :=
  ∀ m ∈ Finset.range (n + 1), ∀ j ∈ Finset.range n,
    (Finset.univ.filter fun i : Fin n => i.val < m ∧ (w i).val = j + 1).card ≤
      (Finset.univ.filter fun i : Fin n => i.val < m ∧ (w i).val = j).card

instance (n : ℕ) (w : Fin n → Fin n) : Decidable (IsBallot n w) := by
  unfold IsBallot; infer_instance

/-- A238802 T(n,k): the number of ballot sequences of length `n` with exactly `k` fixed points. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → Fin n =>
    IsBallot n w ∧ (Finset.univ.filter fun i : Fin n => (w i).val = i.val).card = k).card

/-- The conjectured main term `sqrt(2)/(2(k+1)(k-1)!) * exp(sqrt(n) - n/2 - 1/4) * n^(n/2)`. -/
noncomputable def M (k n : ℕ) : ℝ :=
  Real.sqrt 2 / (2 * ((k : ℝ) + 1) * ((k - 1).factorial : ℝ)) *
    Real.exp (Real.sqrt n - (n : ℝ) / 2 - 1 / 4) * (n : ℝ) ^ ((n : ℝ) / 2)

theorem main :
    ∀ k : ℕ, 1 ≤ k →
      Asymptotics.IsLittleO Filter.atTop
        (fun n : ℕ => (T n k : ℝ) / M k n - 1 - 7 / (24 * Real.sqrt n))
        (fun n : ℕ => 1 / Real.sqrt n) := by
  sorry

end OMA.S_oeis_a238802
