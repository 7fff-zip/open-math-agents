import Mathlib

open scoped BigOperators

/-!
# Using an unregularized minimizer to constrain a regularized search

Source: https://mathoverflow.net/questions/383109
Credit: @marcusbuffett

The goal is to minimize f(x) + ‖x‖₂² on the unit cube using a known
minimum-norm minimizer p of f. The first clause justifies restricting the
search to the closed ball of radius ‖p‖₂: every feasible x outside it
has strictly larger regularized objective than p. The ball restriction was
suggested in the discussion by fedja (https://mathoverflow.net/posts/comments/974475).

The two examples have coefficients −1, are multiaffine and nonconvex, and
have the same unique minimizer (1,1) and minimum value −2 for f. Their
regularized minimizers are (2/3,1/3) and (1/3,2/3), respectively. The shared
unregularized optimizer therefore provides the search bound while leaving
the regularized minimizer dependent on the rest of f.
-/

namespace OMA.S_mo_383109

def cube (n : ℕ) : Set (Fin n → ℝ) := Set.Icc 0 1

noncomputable def penalty {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i)^2

noncomputable def regularized {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  f x + penalty x

def minimizes {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Prop :=
  x ∈ cube n ∧ ∀ y ∈ cube n, f x ≤ f y

noncomputable def exampleCost (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  -(x 0 * x 1) - x i

noncomputable def exampleOptimum (i j : Fin 2) : ℝ := if j = i then 2 / 3 else 1 / 3

theorem main : (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (p x : Fin n → ℝ),
    minimizes f p → x ∈ cube n → penalty p < penalty x →
    regularized f p < regularized f x) ∧
  (∀ i : Fin 2, ¬ ConvexOn ℝ (cube 2) (exampleCost i) ∧
    (∀ x, minimizes (exampleCost i) x ↔ x = 1) ∧
    (∀ x, minimizes (regularized (exampleCost i)) x ↔ x = exampleOptimum i)) := by
  sorry

end OMA.S_mo_383109
