import Mathlib

/-!
# SDP relaxation vs LP relaxation

Source: https://mathoverflow.net/questions/248668
Credit: @Aryan-Poonacha

The source takes the integer program for the stable set problem of a graph `G`,

  maximize `∑ i, x i` subject to `x i + x j ≤ 1` for `{i, j} ∈ E`, `x i ∈ {0, 1}`,

its LP relaxation (the integer variables relaxed to lie in `[0, 1]`), and the SDP relaxation
of Lovász,

  maximize `∑ i, ∑ j, X i j` subject to `tr X = 1`, `X i j = 0` if `{i, j} ∈ E(G)`, `X ≻ 0`,

and asks for a proof that the value of the SDP is always at most the value of the LP. Its
formal description: with `α(G)` the stable set number, `z*_LP` the value of the linear
relaxation and `z*_SDP` the value of the SDP, `α(G) ≤ z*_SDP ≤ z*_LP` for every graph `G`.
That formal description is the statement below.

Conventions.
* The LP is the one displayed in the source: one inequality per edge. (A comment on the source
  proposes clique inequalities instead; the question as it stands uses edges.)
* The matrix constraint is read as positive semidefinite, which is the constraint of the
  Lovász SDP and the reading of the answer on the source page (`Y` is PSD, Gram matrix).
  `Matrix.PosSemidef` includes symmetry. Reading it as positive definite gives the same value:
  if `X` is feasible and positive semidefinite, then `(1 - ε) X + (ε / |V|) I` is feasible and
  positive definite for `0 < ε < 1`, and its objective tends to that of `X` as `ε → 0`.
* The value of a maximisation program is the supremum of its objective over the feasible
  points. Both suprema below are over nonempty sets that are bounded above: `x = 0` is LP
  feasible and every feasible `x` has `∑ i, x i ≤ |V|`; a feasible `X` exists once `V` is
  nonempty and every feasible `X` has `∑ i, ∑ j, X i j ≤ |V|`.
* Graphs are finite with a nonempty vertex set. On the empty vertex set the SDP has no
  feasible point (the trace of the empty matrix is `0`), so `z*_SDP` is not defined there.
-/

namespace OMA.S_mo_248668

/-- `x` is feasible for the LP relaxation of the stable set integer program of `G`:
`x i ∈ [0, 1]` for every vertex `i`, and `x i + x j ≤ 1` for every edge `{i, j}`. -/
def LPFeasible {V : Type} (G : SimpleGraph V) (x : V → ℝ) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, G.Adj i j → x i + x j ≤ 1

/-- The value `z*_LP` of the LP relaxation: the supremum of `∑ i, x i` over feasible `x`. -/
noncomputable def zLP {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {z : ℝ | ∃ x : V → ℝ, LPFeasible G x ∧ z = ∑ i, x i}

/-- `X` is feasible for the SDP relaxation: `tr X = 1`, `X i j = 0` for every edge `{i, j}`,
and `X` is positive semidefinite. -/
def SDPFeasible {V : Type} [Fintype V] (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.trace = 1 ∧ (∀ i j, G.Adj i j → X i j = 0) ∧ X.PosSemidef

/-- The value `z*_SDP` of the SDP relaxation: the supremum of `∑ i, ∑ j, X i j` over
feasible `X`. -/
noncomputable def zSDP {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {z : ℝ | ∃ X : Matrix V V ℝ, SDPFeasible G X ∧ z = ∑ i, ∑ j, X i j}

/-- `α(G) ≤ z*_SDP ≤ z*_LP` for every graph `G`. -/
theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (G.indepNum : ℝ) ≤ zSDP G ∧ zSDP G ≤ zLP G := by
  sorry

end OMA.S_mo_248668
