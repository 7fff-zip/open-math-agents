import Mathlib

/-!
# OEIS A393831: Asymptotic expansion for circle derangements that separate neighbors

Source: https://oeis.org/A393831

The labeled seats are arranged in cyclic order. The stronger expansion
claim is expressed by requiring the remainder after every finite
truncation to decay faster than the last retained inverse power.
-/

namespace OMA.S_oeis_a393831

def Adjacent {n : ℕ} (x y : Fin n) : Prop :=
  x ≠ y ∧ ((x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val)

def IsAdmissible {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  (∀ x, p x ≠ x) ∧ ∀ x y, Adjacent x y → ¬Adjacent (p x) (p y)

noncomputable def count (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter IsAdmissible).card

noncomputable def logProbability (n : ℕ) : ℝ :=
  Real.log ((count n : ℝ) / (n.factorial : ℝ))

theorem main :
    ∃ c : ℕ → ℝ, c 0 = -3 ∧ c 1 = -5 ∧ c 2 = -11 ∧ c 3 = -(145 / 6) ∧
      ∀ k : ℕ, Filter.Tendsto
        (fun n : ℕ => (n : ℝ) ^ k *
          (logProbability n - (Finset.range (k + 1)).sum (fun i => c i / (n : ℝ) ^ i)))
        Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a393831
