import FormalConjectures.GreensOpenProblems.«53»

-- Reduction Green53.green_53.R1 of Ben Green's Open Problem 53
-- Credit: @Oceanswave

/-!
# Parity-Check Rank-Nullity Reduction of Ben Green's Open Problem 53

Reduces Ben Green's Open Problem 53 (whether every `K`-partition of `𝔽₂^n` has a color class `A_i`
whose sumset `A_i + A_i` contains an affine subspace of codimension `≤ c(K)`) into two exact,
lossless components:
1. `H1`: **Parity-Check Rank-Nullity & Coloring-to-Partition Bridge** — constructs the linear
   parity-check map `L : 𝔽₂^n →ₗ[ZMod 2] 𝔽₂^(c K)` with `(L w) j = ∑ t, r j t * w t`, applies
   Rank–Nullity (`finrank (range L) + finrank (ker L) = n`) to bound `codim (ker L) ≤ c K`, and
   realizes the coset `v + ker L` as an `AffineSubspace (ZMod 2) (𝔽₂ n)` inside `A_i + A_i`.
2. `H2`: **Elementary Parity-Check Coset Core** — completely eliminates `AffineSubspace`,
   `Submodule`, and `Module.finrank`: for every `K`-coloring `χ : 𝔽₂^n → Fin K`, there exist a
   color `i`, shift `v`, and `c K` parity-check vectors `r : Fin (c K) → 𝔽₂^n` such that every
   `w` orthogonal to all `r j` satisfies `v + w ∈ χ⁻¹(i) + χ⁻¹(i)`.
-/

namespace OMA.R_Green53_green_53_R1

open Function
open scoped Pointwise Classical

/-- Parity-check Rank-Nullity and coloring-to-partition bridge: finding a color `i`, shift `v`, and
`c K` parity-check vectors `r` whose joint kernel shifted by `v` lies in `χ⁻¹(i) + χ⁻¹(i)` implies
`Green53.green_53`. -/
def H1 : Prop :=
  (∃ c : ℕ → ℕ, ∀ (n K : ℕ) (χ : 𝔽₂ n → Fin K),
    ∃ (i : Fin K) (v : 𝔽₂ n) (r : Fin (c K) → 𝔽₂ n),
      ∀ w : 𝔽₂ n, (∀ j : Fin (c K), ∑ t : Fin n, r j t * w t = 0) →
        v + w ∈ {x | χ x = i} + {x | χ x = i}) →
  ∃ c : ℕ → ℕ, ∀ (n K : ℕ) (A : Fin K → Set (𝔽₂ n)),
    (⋃ i, A i) = Set.univ →
    Pairwise (Disjoint on A) →
    ∃ (i : Fin K) (S : AffineSubspace (ZMod 2) (𝔽₂ n)),
      (S : Set (𝔽₂ n)) ⊆ A i + A i ∧
      n ≤ Module.finrank (ZMod 2) S.direction + c K

/-- Elementary parity-check coset core: there exists `c : ℕ → ℕ` such that for every `K`-coloring
`χ : 𝔽₂^n → Fin K`, some color `i` admits a shift `v` and `c K` parity-check vectors `r` with
`v + {w | ∀ j, ∑ t, r j t * w t = 0} ⊆ χ⁻¹(i) + χ⁻¹(i)`. -/
def H2 : Prop :=
  ∃ c : ℕ → ℕ, ∀ (n K : ℕ) (χ : 𝔽₂ n → Fin K),
    ∃ (i : Fin K) (v : 𝔽₂ n) (r : Fin (c K) → 𝔽₂ n),
      ∀ w : 𝔽₂ n, (∀ j : Fin (c K), ∑ t : Fin n, r j t * w t = 0) →
        v + w ∈ {x | χ x = i} + {x | χ x = i}

theorem main : H1 → H2 → type_of% @Green53.green_53 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Green53_green_53_R1
