import FormalConjectures.ErdosProblems.«1152»

-- Reduction Erdos1152.erdos_1152.R1 of Erdős Problem 1152
-- Credit: @Oceanswave

/-!
# Integer Degree-Sequence & Global-Continuity Reduction of Erdős Problem 1152

Reduces Erdős Problem 1152 (almost-everywhere divergence of polynomial interpolation of degree
`< (1 + ε(n)) n` for `ε(n) → 0`) into two exact, lossless components:
1. `H1`: **Floor Degree-Sequence Squeeze & Continuity Bridge** — sets `d n = ⌊(1 + ε n) * n⌋₊`,
   proves `(d n : ℝ) / n → 1` via the squeeze theorem, transfers strict real degree bounds
   `(p n).natDegree < (1 + ε n) * n` into pure-`ℕ` bounds `(p n).natDegree ≤ d n`, and restricts
   a globally continuous `f : ℝ → ℝ` to `ContinuousOn f (Set.Icc (-1) 1)`.
2. `H2`: **Integer Degree-Sequence Divergence Core** — eliminates `ε : ℕ → ℝ` and `ContinuousOn`
   in favor of any integer degree sequence `d : ℕ → ℕ` with `(d n : ℝ) / n → 1` and a globally
   continuous `f : ℝ → ℝ`.
-/

namespace OMA.R_Erdos1152_erdos_1152_R1

open Filter MeasureTheory
open scoped Topology Polynomial Classical

/-- Floor degree-sequence squeeze and global-continuity bridge: a.e. divergence for integer
degree sequences `d n / n → 1` with globally continuous `f` implies `Erdos1152.erdos_1152`. -/
def H1 : Prop :=
  (∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ d : ℕ → ℕ, Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) →
      ∃ f : ℝ → ℝ, Continuous f ∧
        ∀ p : ℕ → ℝ[X],
          (∀ n : ℕ, 1 ≤ n → (p n).natDegree ≤ d n) →
          (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
            ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
              ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t))) →
  ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc (-1 : ℝ) 1) ∧
        ∀ p : ℕ → ℝ[X],
          (∀ n : ℕ, 1 ≤ n → ((p n).natDegree : ℝ) < (1 + ε n) * n) →
          (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
            ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
              ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t))

/-- Integer degree-sequence divergence core: for any triangular node array in `[-1, 1]` and any
degree bound `d : ℕ → ℕ` with `(d n : ℝ) / n → 1`, there is a continuous `f : ℝ → ℝ` whose
interpolants of degree `≤ d n` diverge almost everywhere on `[-1, 1]`. -/
def H2 : Prop :=
  ∀ nodes : ℕ → Finset ℝ, (∀ n, (nodes n).card = n) →
    (∀ n, ∀ x ∈ nodes n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ d : ℕ → ℕ, Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) →
      ∃ f : ℝ → ℝ, Continuous f ∧
        ∀ p : ℕ → ℝ[X],
          (∀ n : ℕ, 1 ≤ n → (p n).natDegree ≤ d n) →
          (∀ n, ∀ x ∈ nodes n, (p n).eval x = f x) →
            ∀ᵐ t ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
              ¬ Tendsto (fun n => (p n).eval t) atTop (𝓝 (f t))

theorem main : H1 → H2 → type_of% @Erdos1152.erdos_1152 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1152_erdos_1152_R1
