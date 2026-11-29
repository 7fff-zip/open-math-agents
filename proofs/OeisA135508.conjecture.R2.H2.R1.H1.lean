import OMAReductions.R_OeisA135508_conjecture_R2_H2_R1

-- Step OeisA135508.conjecture.R2.H2.R1.H1: hypothesis H1 of reduction OeisA135508.conjecture.R2.H2.R1

/-! The square case `r ∣ q² + 2`. The merged reduction already proves it as `square_case`
(through `OeisA135508.SquareIndex.factor_by`: when `r` divides the multiplier `q² + 2` at the
square `q²`, then `q` or `r` divides every later term, in particular `x (q * r)`), so the step
is exactly that theorem. -/

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R2_H2_R1.H1 :=
  OMA.R_OeisA135508_conjecture_R2_H2_R1.square_case
