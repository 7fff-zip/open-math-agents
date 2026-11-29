import Mathlib

/-!
# Modular invariants of special linear groups acting on exterior powers

Source: https://mathoverflow.net/questions/441501
Credit: @xor2k

The question (MathOverflow 441501) reads:
  Let $\mathrm{SL}_n(\mathbb{Z})$ be group of invertible $(n \times n)$-matrices with entries in
  $\mathbb{Z}$ and determinant 1. This acts on $\mathbb{Z}^n$, hence on the exterior power
  $\Lambda^i \mathbb{Z}^n$, and thus on the tensor product $\Lambda^i \mathbb{Z}^n \otimes \mathbb{Z}/m$.
  Are there any triples of integers $n \geq 2$, $0<i<n$, and $m \geq 2$, so that
  $\Lambda^i \mathbb{Z}^n \otimes \mathbb{Z}/m$ contains non-zero $\mathrm{SL}_n(\mathbb{Z})$-invariants?

What is stated: `main` is the existence claim of the question (there is such a triple, together
with a non-zero invariant element). It is false: the invariants are always zero (a proof file
would be a disproof).

Conventions:
* `ℤ^n` is `Fin n → ℤ`; `Λ^i ℤ^n` is `⋀[ℤ]^i (Fin n → ℤ)` (Mathlib's `exteriorPower`), and the
  tensor product is `⋀[ℤ]^i (Fin n → ℤ) ⊗[ℤ] ZMod m` over `ℤ`.
* A matrix `g` in `SL_n(ℤ)` (`Matrix.SpecialLinearGroup (Fin n) ℤ`) acts on `ℤ^n` by matrix-vector
  multiplication (`Matrix.toLin'`), on `Λ^i ℤ^n` by the induced map `exteriorPower.map i`, and
  on the tensor product by that map tensored with the identity of `ZMod m`.
* An invariant is an element fixed by every `g` in `SL_n(ℤ)`.
-/

namespace OMA.S_mo_441501

open scoped TensorProduct

/-- The action of `g ∈ SL_n(ℤ)` on `Λ^i ℤ^n ⊗ ℤ/m`. -/
noncomputable def act (n i m : ℕ) (g : Matrix.SpecialLinearGroup (Fin n) ℤ) :
    ⋀[ℤ]^i (Fin n → ℤ) ⊗[ℤ] ZMod m →ₗ[ℤ] ⋀[ℤ]^i (Fin n → ℤ) ⊗[ℤ] ZMod m :=
  TensorProduct.map (exteriorPower.map i (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℤ)))
    LinearMap.id

/-- There is a triple `n ≥ 2`, `0 < i < n`, `m ≥ 2` such that `Λ^i ℤ^n ⊗ ℤ/m` contains a non-zero
`SL_n(ℤ)`-invariant element. -/
theorem main : ∃ n i m : ℕ, 2 ≤ n ∧ 0 < i ∧ i < n ∧ 2 ≤ m ∧
    ∃ v : ⋀[ℤ]^i (Fin n → ℤ) ⊗[ℤ] ZMod m, v ≠ 0 ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin n) ℤ, act n i m g v = v := by
  sorry

end OMA.S_mo_441501
