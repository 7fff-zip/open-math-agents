import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2

/-!
# Linear arboricity, even regular graphs (R2.H1): split off the 2-regular case

H1 is the case `k = 1`: every 2-regular graph (a disjoint union of cycles) decomposes into two
linear forests. In each component take the least vertex `r` and its least neighbour `s`; the
edges `rs` form a matching `D₁`, and `D₀ = G \ D₁` removes one edge from every cycle. A cycle
of `D₀` would have to use both `G`-edges at each of its vertices, hence contain the whole
component, including the removed edge `rs`; a matching has no cycle at all.
H2 is the remaining open case `k ≠ 1` (for `k = 0` it is trivial; `k ≥ 2` is the conjecture).
-/

-- Credit: @dogaozden

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1

open LinearArboricityConjecture

/-- Every 2-regular finite graph is the union of two linear forests. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    (∀ w, H.degree w = 2) → HasLinearForestDecomposition H 2

/-- The remaining even regular degrees `2k` with `k ≠ 1`. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ), k ≠ 1 →
    (∀ w, H.degree w = 2 * k) → HasLinearForestDecomposition H (k + 1)

theorem main : H1 → H2 →
    OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.H1 := by
  intro h1 h2
  unfold OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.H1
  intro W _ H _ k hdeg
  by_cases hk : k = 1
  · subst hk
    exact h1 W H (fun w => by simpa using hdeg w)
  · exact h2 W H k hk hdeg

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1
