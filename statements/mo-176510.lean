import Mathlib

/-!
# Finite-dimensional inverse limits of double-dual spaces

Source: https://mathoverflow.net/questions/176510/finite-dimensional-inverse-limits-of-double-dual-spaces
Credit: @xor2k

The question (MathOverflow 176510) reads:
  Let $k$ be a field and $\{V_i\}_{i \in I}$ a filtered projective system of $k$-spaces with
  transition maps $f_{ji}: V_j \rightarrow V_i$ for $i \leq j$ (for my purposes we may assume
  the index set is $\mathbb{N}$). For each $i$, let $V_i^{**}$ be the double dual of $V_i$: here
  this is simply the algebraic dual, $Hom_k(Hom_k(V_i, k), k)$. The $V_i^{**}$ also form an
  projective system.
  If $\varprojlim V_i^{**}$ is finite-dimensional over $k$, do we have
  $\varprojlim V_i \simeq \varprojlim V_i^{**}$? (Here there is no assumption that the $V_i$
  themselves are finite-dimensional.)

What is stated: the answer yes, for index set `ℕ`: for every field `k` and every projective
system of `k`-vector spaces indexed by `ℕ` whose inverse limit of double duals is
finite-dimensional, the inverse limit of the system is isomorphic (as a `k`-vector space) to
the inverse limit of the double duals.

Reading choices:
* Index set `ℕ`, as the question allows (for my purposes we may assume the index set is ℕ).
  A projective system indexed by `ℕ` is given by the maps `f n : V (n+1) → V n`; the maps
  `f_{ji}` for `i ≤ j` are their composites, so nothing is lost.
* No finiteness assumption on the `V n`.
* The double dual `V_i^{**}` is `Module.Dual k (Module.Dual k (V i))` (algebraic duals), with the
  transition maps `(f n)^{**}`, that is `(f n).dualMap.dualMap`.
* The inverse limit of a system `(W n, g n)` is the subspace of the product `∀ n, W n` of the
  compatible families, `g n (x (n+1)) = x n` for all `n`.
* `≃` is read as: there is a `k`-linear isomorphism (`Nonempty (_ ≃ₗ[k] _)`).

Where it is settled: the only answer on the page (score 2) argues that the answer is yes: it
reduces to showing that the colimit of the duals `V_i^*` injects into the dual of the limit,
then to the case of a zero limit, where it shows (a sketch with infinite sums of functionals)
that the colimit of the duals is infinite-dimensional unless the system is pro-trivial.
-/

namespace OMA.S_mo_176510

universe u v

/-- The inverse limit of the projective system `W 0 ← W 1 ← W 2 ← ...` with maps
`g n : W (n+1) → W n`: the compatible families in the product. -/
def invLimit (k : Type u) [Field k] (W : ℕ → Type v) [∀ n, AddCommGroup (W n)]
    [∀ n, Module k (W n)] (g : ∀ n, W (n + 1) →ₗ[k] W n) : Submodule k (∀ n, W n) :=
  ⨅ n, LinearMap.ker ((g n).comp (LinearMap.proj (n + 1)) - LinearMap.proj n)

/-- If the inverse limit of the double duals is finite-dimensional, then it is isomorphic to the
inverse limit of the system itself. -/
theorem main :
    ∀ (k : Type u) [Field k] (V : ℕ → Type v) [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
      (f : ∀ n, V (n + 1) →ₗ[k] V n),
      FiniteDimensional k
          (invLimit k (fun n => Module.Dual k (Module.Dual k (V n)))
            (fun n => (f n).dualMap.dualMap)) →
        Nonempty (invLimit k V f ≃ₗ[k]
          invLimit k (fun n => Module.Dual k (Module.Dual k (V n)))
            (fun n => (f n).dualMap.dualMap)) := by
  sorry

end OMA.S_mo_176510
