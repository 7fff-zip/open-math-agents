import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Field.Defs

/-!
# A conjecture about vector space (repost from math.SE)

Source: https://mathoverflow.net/questions/138433 (Thomas Tam, 3 August 2013).
Credit: @xor2k

The posing sentences, quoted from the question:

'Let $V$ be a $(r+1)$-dimensional vector space, and $p$ be a positive integer and
$1\leq p\leq r-1$. Let $$X=\{v_1,\cdots,v_{2r+1-p}\}\subseteq V$$ be a finite set containing
$(2r+1-p)$ different vectors, and $\{u,v\}$ is a linearly-independent set for any $u,v\in X$
such that $u\neq v$. Moreover, for any set of $(2s+2-p)$ vectors in $X$ there exists no
$(s+1)$-dimensional subspace that contains said set, where $s=p,p+1,\cdots,r-1$.

Prove or disprove the following conjecture: $X$ can be divided into two non-intersecting
non-empty subsets $$X=X_1\cup X_2$$ such that $X_1$ consists of $(r+1)$ linearly-independent
vectors and $X_2$ consists of $(r-p)$ linearly-independent vectors.'

Reading choices.

* The question names no field; the claim is stated for a vector space `V` over an arbitrary
  field `K` (so it covers the real case and every finite field).
* `V` is `(r+1)`-dimensional: `Module.finrank K V = r + 1` (this forces finite dimension).
* `1 ≤ p ≤ r - 1` is written `1 ≤ p` and `p + 1 ≤ r`.
* `X` is a `Finset V` with `2 * r + 1 - p` elements (natural subtraction; no truncation occurs
  since `p < r`).
* The pair condition: for different `u, v` in `X` the family `![u, v]` is linearly independent.
* The subspace condition: for every natural `s` with `p ≤ s ≤ r - 1` (written `s + 1 ≤ r`),
  every subset `Y` of `X` with exactly `2 * s + 2 - p` elements and every subspace `W` of `V`
  with `Module.finrank K W = s + 1`, the set `Y` is not contained in `W`.
* `DecidableEq V` is only there so that the union of finsets can be written.
* The conclusion: finsets `X₁`, `X₂` with `X₁ ∪ X₂ = X`, disjoint, both nonempty, with
  `r + 1` and `r - p` elements, each a linearly independent family (indexed by its elements).

The conjecture is stated as the positive claim. No answer on the source page settles it
(the page has no answers).
-/

namespace OMA.S_mo_138433

/-- The conjecture of the question: `X` splits into `r + 1` linearly independent vectors and
`r - p` linearly independent vectors. -/
theorem main :
    ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [DecidableEq V] (r p : ℕ),
      Module.finrank K V = r + 1 → 1 ≤ p → p + 1 ≤ r →
      ∀ X : Finset V, X.card = 2 * r + 1 - p →
        (∀ u ∈ X, ∀ v ∈ X, u ≠ v → LinearIndependent K ![u, v]) →
        (∀ s : ℕ, p ≤ s → s + 1 ≤ r → ∀ Y : Finset V, Y ⊆ X → Y.card = 2 * s + 2 - p →
          ∀ W : Submodule K V, Module.finrank K W = s + 1 → ¬ ((Y : Set V) ⊆ (W : Set V))) →
        ∃ X₁ X₂ : Finset V, X₁ ∪ X₂ = X ∧ Disjoint X₁ X₂ ∧ X₁.Nonempty ∧ X₂.Nonempty ∧
          X₁.card = r + 1 ∧ X₂.card = r - p ∧
          LinearIndependent K (fun v : X₁ => (v : V)) ∧
          LinearIndependent K (fun v : X₂ => (v : V)) := by
  sorry

end OMA.S_mo_138433
