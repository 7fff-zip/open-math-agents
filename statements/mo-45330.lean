import Mathlib

/-!
# Orthogonal representations versus orthogonal matrix representations of graphs

Source: https://mathoverflow.net/questions/45330
Credit: Sudharsan Rajendiran

An orthogonal representation of a graph `G` on vertices `1, ..., n` is an assignment of complex
unit vectors `v₁, ..., vₙ` to the vertices such that `⟨vᵢ, vⱼ⟩ = 0` if and only if `{i, j} ∈ E(G)`.
An orthogonal matrix representation of `G` is an assignment of unitary matrices `U₁, ..., Uₙ`
such that `[Uᵢ† Uⱼ]_{k,k} = 0` for every `k` if and only if `{i, j} ∈ E(G)`. The question asks:
is it true that if there is an orthogonal representation of a certain dimension then there is
always an orthogonal matrix representation of the same dimension? We state the affirmative answer.

Conventions: `G : SimpleGraph (Fin n)`, dimension `d`; vectors are `v i : Fin d → ℂ` with
`⟨x, y⟩ = Σ_k conj(x k) * y k`; unitary matrices are elements of `Matrix.unitaryGroup (Fin d) ℂ`,
and `Uᵢ†` is `star`. The conditions are imposed for pairs of distinct vertices `i ≠ j`
(for `i = j` both sides are automatically false). The question uses the if-and-only-if versions
of both definitions.
-/

namespace OMA.S_mo_45330

/-- The Hermitian inner product `⟨x, y⟩ = Σ_k conj(x k) * y k` on `ℂ^d`. -/
def ip {d : ℕ} (x y : Fin d → ℂ) : ℂ :=
  ∑ k, star (x k) * y k

/-- `v` is an orthogonal representation of `G` in dimension `d`. -/
def IsOrthRep {n d : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n → Fin d → ℂ) : Prop :=
  (∀ i, ip (v i) (v i) = 1) ∧ ∀ i j, i ≠ j → (ip (v i) (v j) = 0 ↔ G.Adj i j)

/-- `U` is an orthogonal matrix representation of `G` in dimension `d`. -/
def IsOrthMatRep {n d : ℕ} (G : SimpleGraph (Fin n))
    (U : Fin n → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∀ i j, i ≠ j → ((∀ k, (star (U i).1 * (U j).1) k k = 0) ↔ G.Adj i j)

theorem main :
    ∀ (n d : ℕ) (G : SimpleGraph (Fin n)),
      (∃ v : Fin n → Fin d → ℂ, IsOrthRep G v) →
        ∃ U : Fin n → Matrix.unitaryGroup (Fin d) ℂ, IsOrthMatRep G U := by
  sorry

end OMA.S_mo_45330
