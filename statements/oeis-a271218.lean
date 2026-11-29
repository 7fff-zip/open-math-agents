import Mathlib

namespace Burns

/-- The total symmetric matching count A047974, by looking at the partner of
the first site in a matching folded at its reflection axis. -/
noncomputable def base : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n+2 => base (n+1)+2*((n:ℝ)+1)*base n

/-- Burns's exact five-term enumeration in A271218. Its independent four-term
linear-diagram characterization follows from Krasko & Omelchenko, Lemma 3.2,
by flipping the second half and excluding the fixed central chord. -/
noncomputable def diagrams : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 12
  | n+5 => 2*diagrams (n+4)+(2*(n:ℝ)+7)*diagrams (n+3)-
      (2*(n:ℝ)+5)*diagrams (n+2)+2*diagrams (n+1)-diagrams n

noncomputable def normDiagrams (n : ℕ) : ℝ :=
  (2:ℝ)^(-(1/2:ℝ))*Real.exp (-(5/8:ℝ))*
  (2*(n:ℝ)/Real.exp 1)^((n:ℝ)/2)*Real.exp (Real.sqrt ((n:ℝ)/2))

open Filter Topology
def Statement : Prop :=
  Tendsto (fun n=>diagrams n/normDiagrams n) atTop (𝓝 1) ∧
  Tendsto (fun n=>diagrams (n+1)/diagrams n/Real.sqrt (2*((n:ℝ)+1))) atTop (𝓝 1) ∧
  Tendsto (fun n=>diagrams n/base n) atTop (𝓝 (1/Real.sqrt (Real.exp 1)))
end Burns

namespace OMA.S_oeis_a271218
theorem main : Burns.Statement := by sorry
end OMA.S_oeis_a271218
