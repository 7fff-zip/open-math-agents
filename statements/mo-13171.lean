import Mathlib

/-!
# How many trial picks expectedly sufficient to cover a sample space?

Source: https://mathoverflow.net/questions/13171
Credit: @Aryan-Poonacha
-/

namespace OMA.S_mo_13171

open Finset

-- Each ordered history of t independent uniform draws has probability
-- 1 / (n.choose r)^t. The union below counts a history once if some point
-- is still missing after t draws, including the initial t = 0.
def histories {n : ℕ} (r t : ℕ) (allowed : Finset (Fin n)) :
    Finset (Fin t → Finset (Fin n)) :=
  Fintype.piFinset (fun _ : Fin t => allowed.powersetCard r)

noncomputable def tailProb (n r t : ℕ) : ℝ :=
  ((univ.biUnion (fun i : Fin n => histories r t (univ.erase i))).card : ℝ) /
    (n.choose r : ℝ)^t

-- For the integer-valued first cover time T, E[T] is the sum of P(T > t)
-- for t starting at zero. This includes infinite waiting time.
noncomputable def expectedDraws (n r : ℕ) : ENNReal :=
  ∑' t : ℕ, ENNReal.ofReal (tailProb n r t)

theorem main : ∀ n r : ℕ, r ≤ n → expectedDraws n r =
    if n = 0 then 0 else if r = 0 then ⊤ else
      ENNReal.ofReal (∑ k ∈ (range (n+1)).erase 0,
        (n.choose k : ℝ) * (-1)^(k+1) *
          ((n.choose r : ℝ) / ((n.choose r : ℝ) - (n-k).choose r))) := by
  sorry

end OMA.S_mo_13171
