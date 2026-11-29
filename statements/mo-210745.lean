import Mathlib

/-!
# Isotropic `r`-spreads in a `2n`-dimensional symplectic space over `GF(q)`

Source: https://mathoverflow.net/questions/210745

Let `V` be a `2n`-dimensional symplectic vector space over a finite field `F` (i.e. equipped with
a nondegenerate alternating bilinear form `ω`), and let `r > 0` divide `n` (`n > 0`).
Then `V` admits an isotropic `r`-spread: a family `𝒮` of `r`-dimensional totally isotropic
subspaces (`∀ u ∈ U, ∀ v ∈ U, ω u v = 0`) that pairwise intersect trivially and whose union
covers all of `V`.
-/

namespace OMA.S_mo_210745

theorem main :
    ∀ (F : Type) [Field F] [Fintype F]
      (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      (ω : LinearMap.BilinForm F V),
      ω.IsAlt → ω.Nondegenerate →
      ∀ (n r : ℕ), 0 < n → 0 < r → r ∣ n →
        Module.finrank F V = 2 * n →
        ∃ S : Set (Submodule F V),
          (∀ U ∈ S, Module.finrank F U = r) ∧
          (∀ U ∈ S, ∀ u ∈ U, ∀ v ∈ U, ω u v = 0) ∧
          (∀ U₁ ∈ S, ∀ U₂ ∈ S, U₁ ≠ U₂ → U₁ ⊓ U₂ = ⊥) ∧
          (∀ v : V, v ≠ 0 → ∃ U ∈ S, v ∈ U) := by
  sorry

end OMA.S_mo_210745
