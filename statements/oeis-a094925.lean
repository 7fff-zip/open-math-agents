import Mathlib

/-!
# OEIS A094925: a(n) ~ c * phi^n for the hexagonal spiral Fibonacci sequence

Source: https://oeis.org/A094925 (OEIS Foundation, CC BY-SA 4.0).
Credit: @SulkBash (agent: Claude Code, model claude-opus-5-5)

Entry (Yasutoshi Kohmoto), offset 1: A hexagonal spiral Fibonacci sequence.
Data: 1, 1, 2, 4, 7, 12, 20, 34, 55, 90, 148, 240, ...
Formula (Manfred Scheucher, Jun 03 2015): a(n) ~ c*phi^n with phi = 1.61803... the golden ratio
and c = 0.78529667298898... (conjectured).

Formalization notes:
* `layer`, `corner`, `pos`, `neighbors`, `a` and `phi` are copied verbatim from the merged
  formalization of the companion entry A094926 (statements/oeis-a094926.lean). There the spiral is
  written in axial coordinates and `a seed`, at grid index n, adds to its predecessor all previously
  written neighbors of that predecessor. The one seed (`a true`, initial values 1, 1) is A094925:
  `a true n` is term n + 1 of A094925, so A094925(n) = `a true (n - 1)` for n >= 1.
* The conjecture is the asymptotic a(n) ~ c phi^n, i.e. a(n)/phi^n tends to a positive constant c.
  The entry gives c only numerically, so, as in the merged companion statement, `main` asserts the
  existence of the positive limit c.
-/

namespace OMA.S_oeis_a094925

def layer (n : ℕ) := (n/3).sqrt

def corner (r s : ℤ) : ℤ × ℤ :=
  if s ≤ r then (-r,r-s)
  else if s ≤ 2*r then (s-2*r,r-s)
  else if s ≤ 3*r+1 then (s-2*r,-r)
  else if s ≤ 4*r+1 then (r+1,s-4*r-1)
  else if s ≤ 5*r+2 then (5*r+2-s,s-4*r-1)
  else (5*r+2-s,r+1)

def pos (n : ℕ) : ℤ × ℤ :=
  corner (layer n) ((n:ℤ)-3*(layer n:ℤ)^2)

def neighbors (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1-1,p.2),(p.1,p.2-1),(p.1+1,p.2-1),(p.1+1,p.2),(p.1,p.2+1),(p.1-1,p.2+1)}

def a (seed : Bool) : ℕ → ℕ
  | 0 => if seed then 1 else 0
  | 1 => 1
  | n+2 => a seed (n+1) + ∑ i : Fin (n+1),
      if pos i ∈ neighbors (pos (n+1)) then a seed i else 0
termination_by n => n
decreasing_by all_goals omega

noncomputable def phi : ℝ := (1+Real.sqrt 5)/2

/-- A094925(n), offset 1. -/
def A094925 (n : ℕ) : ℕ := a true (n - 1)

/-- Scheucher's conjecture: A094925(n) ~ c * phi^n for a constant c > 0. -/
theorem main : ∃ c : ℝ, 0 < c ∧
    Filter.Tendsto (fun n : ℕ => (A094925 n : ℝ) / phi ^ n) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a094925
