import Mathlib

/-!
# Gram operator on countably many vectors

Source: https://mathoverflow.net/questions/491296

Status: MathOverflow 491296 had no answers in the catalogue snapshot. `main` states the
affirmative answer to the question.

Question (NYG, MathOverflow 491296, 2025; CC BY-SA 4.0). I have two sets of countably many vectors
`{u_k}`, `{v_k}` lying in a finite-dimensional space `ℂ^K`. They satisfy the relation
`⟨u_k, u_h⟩ = ⟨v_k, v_h⟩` for every `k, h`. Does there exist a unitary `U` on `ℂ^K` transforming
`u_k ↦ v_k` for every `k`?

Formalization notes:
* `ℂ^K` with its standard inner product is `EuclideanSpace ℂ (Fin K)`; a unitary operator on it is
  a linear isometric automorphism `EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K)`.
* The countable families are indexed by `ℕ` (a finite family is the special case where the
  remaining vectors are all `0` in both families).
* Not formalized: the asker's motivation (vector-valued functions on the circle) and the aside
  about infinite-dimensional spaces.
-/

namespace OMA.S_mo_491296

/-- Two countable families in `ℂ^K` with the same Gram matrix differ by a unitary. -/
theorem main : ∀ (K : ℕ) (u v : ℕ → EuclideanSpace ℂ (Fin K)),
    (∀ k h, inner ℂ (u k) (u h) = inner ℂ (v k) (v h)) →
    ∃ U : EuclideanSpace ℂ (Fin K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin K), ∀ k, U (u k) = v k := by
  sorry

end OMA.S_mo_491296
