import Mathlib

/-!
# Square real orthogonal designs exist for n = 2, 4, 8

The question defines a real orthogonal design in n variables as an m x n matrix whose entries
come from {+-x_1, ..., +-x_n} and which satisfies A A^T = (x_1^2 + ... + x_n^2) I_m, and recalls
that for square matrices (m = n) such a design is known to exist iff n = 2, 4 or 8. This
formalizes only the existence half for n in {2, 4, 8}: an n x n matrix whose (i, j) entry is
sigma(i, j) * x_{s(i, j)} with sigma(i, j) = +-1 and s(i, j) an index, such that for all real
x_1, ..., x_n the rows are orthogonal with squared norm x_1^2 + ... + x_n^2. (The nonexistence
for other n and the question about the largest m for non-square designs are not formalized.)

Source: https://mathoverflow.net/questions/253095
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_253095

theorem main : ∀ n ∈ ({2, 4, 8} : Finset ℕ),
    ∃ (s : Fin n → Fin n → Fin n) (σ : Fin n → Fin n → ℤ),
      (∀ i j, σ i j = 1 ∨ σ i j = -1) ∧
      ∀ (x : Fin n → ℝ) (i k : Fin n),
        ∑ j, ((σ i j : ℝ) * x (s i j)) * ((σ k j : ℝ) * x (s k j)) =
          if i = k then ∑ j, x j ^ 2 else 0 := by sorry

end OMA.S_mo_253095
