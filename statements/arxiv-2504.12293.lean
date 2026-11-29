import Mathlib

open MeasureTheory
open scoped BigOperators

namespace OMA.S_arxiv_2504_12293

abbrev Site := ℤ × ℤ

/-- Each site has independent marks and two independent sequences of waiting times. -/
abbrev Sample := (Site × (ℤ ⊕ (Bool × ℕ))) → ℝ

noncomputable def law : Measure Sample :=
  Measure.infinitePi (fun _ => ProbabilityTheory.expMeasure 1)

/-- Time elapsed to the kth ring in the specified direction from time zero. -/
def ringTime (input : Sample) (z : Site) (forward : Bool) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, input (z, Sum.inr (forward, j))

/-- Strict counting backward and weak counting forward give the right-continuous process. -/
noncomputable def ringCount (input : Sample) (z : Site) (forward : Bool) (u : ℝ) : ℕ :=
  {k : ℕ | if forward then ringTime input z forward (k + 1) ≤ u
    else ringTime input z forward (k + 1) < u}.ncard

noncomputable def weights (input : Sample) (t : ℝ) (z : Site) : ℝ :=
  let index : ℤ := if 0 ≤ t then (ringCount input z true t : ℤ)
    else -(ringCount input z false (-t) : ℤ)
  input (z, Sum.inl index)

def Step (x y : Site) : Prop :=
  y = x + (1, 0) ∨ y = x + (0, 1)

def weightSum (w : Site → ℝ) (p : ℕ → Site) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), w (p k)

/-- A bi-infinite up-right path using both directions, maximizing each finite segment. -/
def NontrivialBigeodesic (w : Site → ℝ) (path : ℤ → Site) : Prop :=
  (∀ j, Step (path j) (path (j + 1))) ∧
  (∃ j, path (j + 1) = path j + (1, 0)) ∧
  (∃ j, path (j + 1) = path j + (0, 1)) ∧
  ∀ (j : ℤ) (n : ℕ) (p : ℕ → Site),
    p 0 = path j → p n = path (j + (n : ℤ)) →
    (∀ k < n, Step (p k) (p (k + 1))) →
    weightSum w p n ≤ weightSum w (fun k => path (j + (k : ℤ))) n

def exceptionalTimes (input : Sample) : Set ℝ :=
  {t | ∃ path : ℤ → Site, NontrivialBigeodesic (weights input t) path}

/-- Conjecture 4 of https://arxiv.org/abs/2504.12293. -/
theorem main :
    ∀ᵐ input ∂law, dimH (exceptionalTimes input) = 0 := by
  sorry

end OMA.S_arxiv_2504_12293
