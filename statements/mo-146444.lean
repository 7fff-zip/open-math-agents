import Mathlib

open scoped BigOperators Matrix

/-!
# Relative entropy between two stationary distributions

Source: https://mathoverflow.net/questions/146444
Credit: @marcusbuffett

The question asks for an upper bound on the Kullback–Leibler divergence
between stationary distributions in terms of their finite irreducible
transition matrices P and Q. Sum the powers from zero through N. If c > 0
is a lower bound for the entries of the sum for Q and B > 0 is an upper
bound for the entries of the sum for P, the divergence is at most log(B/c).

The theorem also shows such inputs always exist. One can increase N until
every entry in the sum for Q is positive, take its minimum for c, and take
the maximum entry of the sum for P for B.
-/

namespace OMA.S_mo_146444

def transition {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1

def irreducible {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, ∃ m : ℕ, 0 < (M ^ m) i j

def stationary {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ p ᵥ* M = p

noncomputable def powerSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) (i j : Fin n) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), (M ^ m) i j

noncomputable def divergence {n : ℕ} (p q : Fin n → ℝ) : ℝ :=
  ∑ i, p i * (Real.log (p i) - Real.log (q i))

theorem main : ∀ (n : ℕ), 0 < n → ∀ (P Q : Matrix (Fin n) (Fin n) ℝ) (p q : Fin n → ℝ),
    transition P → transition Q → irreducible P → irreducible Q →
    stationary P p → stationary Q q →
    (∃ (N : ℕ) (c B : ℝ), 0 < c ∧ 0 < B ∧
      (∀ i j, c ≤ powerSum Q N i j) ∧ (∀ i j, powerSum P N i j ≤ B)) ∧
    (∀ (N : ℕ) (c B : ℝ), 0 < c → 0 < B →
      (∀ i j, c ≤ powerSum Q N i j) → (∀ i j, powerSum P N i j ≤ B) →
      divergence p q ≤ Real.log (B / c)) := by
  sorry

end OMA.S_mo_146444
