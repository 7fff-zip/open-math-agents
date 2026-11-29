import Mathlib

/-!
# Continuity of logarithm on formal tensor series

Source: https://mathoverflow.net/questions/392522

Words index the standard orthonormal tensor bases. The weighted norms
are increasing in the weight, so a single weighted-norm ball suffices
as a basic neighbourhood. The first conjunct asks whether the formal
logarithm even takes values in the specified target space.
-/

open scoped BigOperators

namespace OMA.S_mo_392522

abbrev Series (d : ℕ) := List (Fin d) → ℝ

def unit (d : ℕ) : Series d :=
  fun w => if w = [] then 1 else 0

def tensorPower {d : ℕ} (u : Series d) : ℕ → Series d
  | 0 => unit d
  | k + 1 => fun w => ∑ j ∈ Finset.range (w.length + 1),
      u (w.take j) * tensorPower u k (w.drop j)

noncomputable def formalLog {d : ℕ} (v : Series d) : Series d :=
  fun w => ∑ k ∈ Finset.range w.length,
    ((-1 : ℝ) ^ k / (k + 1)) * tensorPower (v - unit d) (k + 1) w

noncomputable def tensorNorm {d : ℕ} (v : Series d) (n : ℕ) : ℝ :=
  Real.sqrt (∑ w : Fin n → Fin d, v (List.ofFn w) ^ 2)

def entire {d : ℕ} (v : Series d) : Prop :=
  ∀ weight : ℝ, 0 < weight → Summable (fun n : ℕ => tensorNorm v n * weight ^ n)

noncomputable def weightedNorm {d : ℕ} (v : Series d) (weight : ℝ) : ℝ :=
  ∑' n : ℕ, tensorNorm v n * weight ^ n

theorem main : ∀ d : ℕ,
    (∀ v : Series d, v [] = 1 → entire v → entire (formalLog v)) ∧
    (∀ v : Series d, v [] = 1 → entire v →
      ∀ weight ε : ℝ, 0 < weight → 0 < ε →
        ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
          ∀ u : Series d, u [] = 1 → entire u → weightedNorm (u - v) K < δ →
            weightedNorm (formalLog u - formalLog v) weight < ε) := by sorry

end OMA.S_mo_392522
