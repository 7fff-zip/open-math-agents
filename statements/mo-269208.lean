import Mathlib

/-!
# Perturbation of a rank-restricted product of matrices

Source: https://mathoverflow.net/questions/269208
Credit: @ivillar

Status: open question (MathOverflow, Serghei, 2017-05-07).

Let $W_i \in \mathbb{R}^{d_i \times d_{i - 1}}$, $i = 1, 2$, $d := \min d_i$. Consider
$R := W_2 W_1$ with $\textrm{rank}(R) \leq d$. Can we obtain any matrix close to $R$ and of rank
not larger than that of $R$ by small perturbations of the factors $W_j$? More formally, let
$\epsilon>0$ be given. Can we then find a $\delta>0$ such that for any $P$ with
$\|P-R\|<\delta$ and $\textrm{rank}(P) \leq d$, there are $V_i$ such that $V_2V_1=P$ and
$\|V_i-W_i\|<\epsilon$? (The asker hopes that the statement is true.)

`main` is the asker's formal statement. A disproof is a counterexample.

Formalization notes:
* `d = min d₀ (min d₁ d₂)`. Every `d₂ × d₀` matrix has rank at most `min d₀ d₂`, so this
  agrees with reading `d` as `min d₁ d₂`.
* The norm is not specified in the question; in fixed finite dimensions all norms are
  equivalent and the `ε`–`δ` statement does not depend on the choice, so we use the entrywise
  maximum norm: `‖M‖ < δ` is written `∀ i j, |M i j| < δ`.
-/

namespace OMA.S_mo_269208

theorem main : ∀ (d₀ d₁ d₂ : ℕ) (W₁ : Matrix (Fin d₁) (Fin d₀) ℝ)
    (W₂ : Matrix (Fin d₂) (Fin d₁) ℝ),
    (W₂ * W₁).rank ≤ min d₀ (min d₁ d₂) →
    ∀ ε > 0, ∃ δ > 0, ∀ P : Matrix (Fin d₂) (Fin d₀) ℝ,
      (∀ i j, |P i j - (W₂ * W₁) i j| < δ) → P.rank ≤ min d₀ (min d₁ d₂) →
      ∃ (V₁ : Matrix (Fin d₁) (Fin d₀) ℝ) (V₂ : Matrix (Fin d₂) (Fin d₁) ℝ),
        V₂ * V₁ = P ∧ (∀ i j, |V₁ i j - W₁ i j| < ε) ∧ (∀ i j, |V₂ i j - W₂ i j| < ε) := by
  sorry

end OMA.S_mo_269208
