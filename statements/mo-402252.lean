import Mathlib.Topology.MetricSpace.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Compactness of symmetric power of a compact space

Source: https://mathoverflow.net/questions/402252 (Sunrit, 21 August 2021).
Credit: @yhay81

Let `(X, d)` be a compact metric space and `K` a natural number. On `X^K` (here `Fin K → X`)
the question puts
`ρ(α, β) = min_τ ∑_i d(α_i, β_{τ(i)})`, the minimum over all permutations `τ` of the `K`
indices. The asker has checked that `ρ` is a metric on the quotient `X^K / ∼`, where
`α ∼ β` when `β` is a permutation of `α` (indeed `ρ(α, β) = 0` exactly when `α ∼ β`), and asks
whether `(X^K / ∼, ρ)` is compact.

A metric space is compact if and only if it is sequentially compact, and a sequence of
classes is a sequence of representatives. So the question is stated here in that form: for
every sequence `α` in `X^K` there are a strictly increasing `φ : ℕ → ℕ` and a point `β` of
`X^K` with `ρ(α (φ n), β) → 0`.
-/

namespace OMA.S_mo_402252

/-- `rho α β = min over permutations τ of ∑_i d(α_i, β_{τ i})`. -/
noncomputable def rho {X : Type*} [MetricSpace X] {K : ℕ} (α β : Fin K → X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun τ : Equiv.Perm (Fin K) => ∑ i, dist (α i) (β (τ i)))

/-- `(X^K / ∼, ρ)` is (sequentially) compact for every compact metric space `X`. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (K : ℕ) (α : ℕ → Fin K → X),
      ∃ (φ : ℕ → ℕ) (β : Fin K → X), StrictMono φ ∧
        Filter.Tendsto (fun n => rho (α (φ n)) β) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_402252
