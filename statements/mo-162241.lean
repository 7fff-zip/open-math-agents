import Mathlib

/-!
A sufficient condition for the binary identity solution to maximize the objective of
the packing LP with equality matrix [I,B]. Columns of B are represented by their
supports. For the probabilistic version choose a uniform subset H of the m rows,
give these identity columns cost M and the others cost 1, and give every remaining
column any cost between 1 and M. If each column meets at least d rows, at most
k * 2^(m-d) of the 2^m choices fail, so the failure probability is at most
k / 2^d when d <= m. The binary point under consideration uses every identity
column once and every other column zero times.
Source: https://mathoverflow.net/q/162241
-/

namespace OMA.S_mo_162241

def IdentityOptimal {m k : ℕ} (B : Fin k → Finset (Fin m))
    (w : Fin m → ℕ) (c : Fin k → ℕ) : Prop :=
  ∀ (s : Fin m → ℝ) (x : Fin k → ℝ), (∀ i, 0 ≤ s i) → (∀ j, 0 ≤ x j) →
    (∀ i, s i + ∑ j, (if i ∈ B j then x j else 0) = 1) →
    (∑ i, (w i : ℝ) * s i) + (∑ j, (c j : ℝ) * x j) ≤ ∑ i, (w i : ℝ)

def rowCost {m : ℕ} (M : ℕ) (H : Finset (Fin m)) (i : Fin m) : ℕ :=
  if i ∈ H then M else 1

noncomputable def failures {m k : ℕ} (B : Fin k → Finset (Fin m))
    (c : Fin k → ℕ) (M : ℕ) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter fun H => ¬ IdentityOptimal B (rowCost M H) c

theorem main : 
    ∀ (m k : ℕ) (B : Fin k → Finset (Fin m)) (c : Fin k → ℕ),
    (∀ w : Fin m → ℕ, (∀ j, c j ≤ ∑ i ∈ B j, w i) → IdentityOptimal B w c) ∧
    (∀ (M d : ℕ), 1 ≤ M → (∀ j, 1 ≤ c j ∧ c j ≤ M) →
      (∀ j, d ≤ (B j).card) → (failures B c M).card ≤ k * 2 ^ (m - d)) := by sorry

end OMA.S_mo_162241
