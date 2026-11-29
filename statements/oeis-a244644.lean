import Mathlib

/-!
# OEIS A244644: Archimedes iterations for Pi

Source: https://oeis.org/A244644
Credit: @max-otc

Claim: there is a real c in [0.08554, 0.10264] with a(n) = floor(n*log(10)/log(4) + c) for all n ≥ 0.
Conventions: offset 0. a(n) is the least k such that upp(k) - Pi < 1/10^n, where upp is the circumscribed
perimeter in Archimedes's scheme (upp(0) = 2*sqrt 3, low(0) = 3, upp(k+1) = 2*upp*low/(upp+low),
low(k+1) = sqrt(upp(k+1)*low(k))). This choice of upp matches the listed data.
Not stated here: the remark on critical values at a(74), a(133), ... (only a belief used to narrow c).
-/

namespace OMA.S_oeis_a244644

/-- One step of Archimedes's scheme on the pair (upp, low). -/
noncomputable def step (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 * p.2 / (p.1 + p.2), Real.sqrt (2 * p.1 * p.2 / (p.1 + p.2) * p.2))

/-- The pair (upp k, low k), starting from hexagons. -/
noncomputable def pairSeq (k : ℕ) : ℝ × ℝ :=
  step^[k] (2 * Real.sqrt 3, 3)

/-- The circumscribed approximation upp(k). -/
noncomputable def upp (k : ℕ) : ℝ := (pairSeq k).1

/-- a(n): least number of iterations with upp(k) - Pi < 1/10^n. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | upp k - Real.pi < 1 / (10 : ℝ) ^ n}

theorem main : ∃ c : ℝ, 0.08554 ≤ c ∧ c ≤ 0.10264 ∧
    ∀ n : ℕ, a n = ⌊(n : ℝ) * Real.log 10 / Real.log 4 + c⌋₊ := by
  sorry

end OMA.S_oeis_a244644
