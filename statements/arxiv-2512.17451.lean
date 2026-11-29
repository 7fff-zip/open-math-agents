import Mathlib

open scoped BigOperators ENNReal NNReal

namespace OMA.S_arxiv_2512_17451

noncomputable def box (twoSided : Bool) (n : ℕ) : Finset ℤ :=
  Finset.Icc (if twoSided then -(n : ℤ) else 0) (n : ℤ)

def edgeUniverse (V : Finset ℤ) : Finset (ℤ × ℤ) :=
  (V ×ˢ V).filter fun e => e.1 < e.2

def finiteGraph (V : Finset ℤ) (s : Finset (ℤ × ℤ)) : SimpleGraph
    {v : ℤ // v ∈ V} where
  Adj v w := v ≠ w ∧ ((v.val, w.val) ∈ s ∨ (w.val, v.val) ∈ s)
  symm := by
    constructor
    intro v w h
    exact ⟨Ne.symm h.1, Or.symm h.2⟩
  loopless := by
    constructor
    intro v h
    exact h.1 rfl

noncomputable def weight (β : ℝ≥0) (V : Finset ℤ) (s : Finset (ℤ × ℤ)) : ℝ :=
  (2 : ℝ) ^ Nat.card (finiteGraph V s).ConnectedComponent *
    ∏ e ∈ s, (Real.exp ((β : ℝ) / ((e.2 - e.1 : ℤ) : ℝ) ^ 2) - 1)

def Escapes (V : Finset ℤ) (s : Finset (ℤ × ℤ)) (v : ℤ) (R : ℕ) : Prop :=
  ∃ x y : {u : ℤ // u ∈ V},
    x.val = v ∧ R < (y.val - v).natAbs ∧ (finiteGraph V s).Reachable x y

noncomputable def escapeProbability (twoSided : Bool) (β : ℝ≥0)
    (v : ℤ) (R n : ℕ) : ℝ≥0∞ := by
  classical
  let V := box twoSided n
  let configurations := (edgeUniverse V).powerset
  exact ENNReal.ofReal
    ((∑ s ∈ configurations.filter (fun s => Escapes V s v R), weight β V s) /
      ∑ s ∈ configurations, weight β V s)

def NoPercolation (twoSided : Bool) (β : ℝ≥0) : Prop :=
  ∀ v : ℤ, (⨅ R : ℕ, ⨆ n : ℕ, escapeProbability twoSided β v R n) = 0

noncomputable def criticalBeta (twoSided : Bool) : ℝ≥0∞ :=
  sSup {b | ∃ β : ℝ≥0, b = (β : ℝ≥0∞) ∧ NoPercolation twoSided β}

/-- Problem 1, one-sided and two-sided free-boundary thresholds at exponent two. -/
theorem main : criticalBeta false = criticalBeta true := by
  sorry

end OMA.S_arxiv_2512_17451
