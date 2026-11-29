import Mathlib

/-!
# Finite Coxeter order and finite outer automorphism group of a poset incidence algebra

Source: https://mathoverflow.net/questions/377997
Credit: Sudharsan Rajendiran

Let `P` be a finite connected poset. Its Cartan matrix `C_P` has entries `c_{ij} = 1` if `i ≤ j` and
`0` otherwise, and its Coxeter matrix is `M_P = -C_P^{-1} C_P^T`. The question asks: if `M_P` has
finite order (`M_P^k = 1` for some `k ≥ 1`), does the incidence algebra `A_P` have finite outer
automorphism group over every field? The asker reports that this is true for all posets with at most
7 points; we state the affirmative answer.

Conventions: `C_P` and `M_P` are rational matrices (`C_P` is unitriangular for a linear extension, so
it is invertible). Connected means the comparability graph of `P` is connected. The incidence algebra
is Mathlib's `IncidenceAlgebra K P`, a `K`-algebra. The outer automorphism group `Aut_K(A) / Inn(A)`
is finite iff finitely many automorphisms `ψ` represent all cosets, i.e. every `K`-algebra
automorphism `φ` has the form `x ↦ ψ (u x u⁻¹)` for some `ψ` in a fixed finite set and some unit `u`.
-/

namespace OMA.S_mo_377997

/-- The Cartan matrix of `P`: entry `1` if `i ≤ j`, else `0`. -/
def cartan (P : Type) [LE P] [DecidableLE P] : Matrix P P ℚ :=
  fun i j => if i ≤ j then 1 else 0

/-- The Coxeter matrix `M_P = -C_P^{-1} C_P^T`. -/
noncomputable def coxeter (P : Type) [Fintype P] [DecidableEq P] [LE P] [DecidableLE P] :
    Matrix P P ℚ :=
  -((cartan P)⁻¹ * (cartan P).transpose)

/-- `P` is connected: its comparability graph is connected (in particular `P` is nonempty). -/
def IsConnectedPoset (P : Type) [LE P] : Prop :=
  (SimpleGraph.fromRel fun a b : P => a ≤ b).Connected

/-- The outer automorphism group of the `K`-algebra `A` is finite: finitely many automorphisms
represent all cosets of the inner automorphisms. -/
def FiniteOuterAut (K A : Type) [CommRing K] [Ring A] [Algebra K A] : Prop :=
  ∃ S : Set (A ≃ₐ[K] A), S.Finite ∧
    ∀ φ : A ≃ₐ[K] A, ∃ ψ ∈ S, ∃ u : Aˣ, ∀ x : A, φ x = ψ ((u : A) * x * ((u⁻¹ : Aˣ) : A))

theorem main :
    ∀ (P : Type) [PartialOrder P] [Fintype P] [DecidableEq P] [DecidableLE P]
      [LocallyFiniteOrder P], IsConnectedPoset P → (∃ k : ℕ, 0 < k ∧ coxeter P ^ k = 1) →
      ∀ (K : Type) [Field K], FiniteOuterAut K (IncidenceAlgebra K P) := by
  sorry

end OMA.S_mo_377997
