import Mathlib

/-!
# OEIS A242819: permutations by occurrences of the consecutive step pattern up, down, down

Source: https://oeis.org/A242819
Credit: Sudharsan Rajendiran

T(n,k) is the number of permutations of [n] with exactly k occurrences of the consecutive step
pattern up, down, down. Vaclav Kotesovec (Aug 26 2014) observed that column k is asymptotic to
`c(k) * (3*sqrt(3)/(2*Pi))^n * n! * n^k`, identified numerically
`c(0) = (1 + exp(Pi/sqrt(3))) * sqrt(3)/(2*Pi)`, and conjectured
`c(k) = c(0) * (c(0) - 1)^k / (3^k * k!)`.
We state the resulting asymptotic for every fixed column k, with these explicit constants.

Conventions: a permutation of [n] is `σ : Equiv.Perm (Fin n)`; an occurrence is a position i
(0-based) with `σ i < σ (i+1) > σ (i+2) > σ (i+3)`.
-/

namespace OMA.S_oeis_a242819

/-- The number of occurrences of the consecutive step pattern up, down, down in `σ`. -/
def occ {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun i : Fin n => ∃ j₁ j₂ j₃ : Fin n,
    j₁.val = i.val + 1 ∧ j₂.val = i.val + 2 ∧ j₃.val = i.val + 3 ∧
      σ i < σ j₁ ∧ σ j₂ < σ j₁ ∧ σ j₃ < σ j₂).card

/-- A242819: T(n,k), the number of permutations of [n] with exactly k occurrences of the
consecutive step pattern up, down, down. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => occ σ = k).card

/-- The constant `c(0) = (1 + exp(Pi/sqrt(3))) * sqrt(3)/(2*Pi)`. -/
noncomputable def c0 : ℝ :=
  (1 + Real.exp (Real.pi / Real.sqrt 3)) * Real.sqrt 3 / (2 * Real.pi)

/-- The conjectured constant `c(k) = c(0) * (c(0) - 1)^k / (3^k * k!)`. -/
noncomputable def c (k : ℕ) : ℝ :=
  c0 * (c0 - 1) ^ k / (3 ^ k * (k.factorial : ℝ))

theorem main : ∀ k : ℕ,
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (T n k : ℝ))
      (fun n : ℕ => c k * (3 * Real.sqrt 3 / (2 * Real.pi)) ^ n * (n.factorial : ℝ) *
        (n : ℝ) ^ k) := by
  sorry

end OMA.S_oeis_a242819
