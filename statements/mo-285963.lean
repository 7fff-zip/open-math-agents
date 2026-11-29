import Mathlib

/-!
# MathOverflow 285963: generalizations of Kotlov's theorem on the Hamming cube

Source: https://mathoverflow.net/questions/285963
Credit: Sudharsan Rajendiran

Known theorem: if `S` is a set of fewer than `2^(n-1)` vertices of the cube `Q_n`, then
`Q_n[V \ S]` has a connected component containing edges in all `n` directions. The question (2017)
proposes two generalizations, for `k < n` and `|S| < 2^(n-k)`:
Conjecture 1: `Q_n[V \ S]` has a connected component containing a `k`-dimensional subcube in each of
the `binom(n,k)` directions.
Conjecture 2 (which implies Conjecture 1): there is a `(k-1)`-facet connected component (two
`k`-subcubes of `Q_n[V \ S]` are adjacent when they share a common `(k-1)`-dimensional facet; take the
transitive closure) containing a `k`-subcube in each of the `binom(n,k)` directions.
We state both conjectures as a conjunction (Conjecture 2 for `1 ≤ k < n`, where facets make sense).

Conventions: vertices are `Fin n → Bool`, adjacent when they differ in exactly one coordinate. The
`k`-subcube in direction `D` (a `k`-element set of coordinates) through `x` is the set of `y` agreeing
with `x` off `D`. A subcube lies in `Q_n[V \ S]` when it avoids `S`. For Conjecture 1 the component is
that of a vertex `v ∉ S` in the induced graph; for Conjecture 2 the component is that of a
`k`-subcube `C₀` avoiding `S`, under the reflexive-transitive closure of facet adjacency.
-/

namespace OMA.S_mo_285963

/-- Adjacency in `Q_n`: the two vertices differ in exactly one coordinate. -/
def Adj {n : ℕ} (a b : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i => a i ≠ b i).card = 1

/-- Adjacency in the induced subgraph `Q_n[V \ S]`. -/
def AdjOff {n : ℕ} (S : Finset (Fin n → Bool)) (a b : Fin n → Bool) : Prop :=
  a ∉ S ∧ b ∉ S ∧ Adj a b

/-- The subcube in direction `D` through `x`: all `y` agreeing with `x` outside `D`. -/
def cube {n : ℕ} (D : Finset (Fin n)) (x : Fin n → Bool) : Set (Fin n → Bool) :=
  {y | ∀ i, i ∉ D → y i = x i}

/-- `C` is a `k`-dimensional subcube of `Q_n[V \ S]`. -/
def IsKCubeOff {n : ℕ} (S : Finset (Fin n → Bool)) (k : ℕ) (C : Set (Fin n → Bool)) : Prop :=
  (∃ D : Finset (Fin n), ∃ x, D.card = k ∧ C = cube D x) ∧ ∀ y ∈ C, y ∉ S

/-- Two `k`-subcubes of `Q_n[V \ S]` share a common `(k-1)`-dimensional facet. -/
def FacetAdj {n : ℕ} (S : Finset (Fin n → Bool)) (k : ℕ) (C₁ C₂ : Set (Fin n → Bool)) : Prop :=
  IsKCubeOff S k C₁ ∧ IsKCubeOff S k C₂ ∧
    ∃ E : Finset (Fin n), ∃ y, E.card = k - 1 ∧ cube E y ⊆ C₁ ∧ cube E y ⊆ C₂

theorem main :
    (∀ n k : ℕ, k < n → ∀ S : Finset (Fin n → Bool), S.card < 2 ^ (n - k) →
      ∃ v, v ∉ S ∧ ∀ D : Finset (Fin n), D.card = k → ∃ x, (∀ y ∈ cube D x, y ∉ S) ∧
        ∀ y ∈ cube D x, Relation.ReflTransGen (AdjOff S) v y) ∧
    (∀ n k : ℕ, 1 ≤ k → k < n → ∀ S : Finset (Fin n → Bool), S.card < 2 ^ (n - k) →
      ∃ C₀, IsKCubeOff S k C₀ ∧ ∀ D : Finset (Fin n), D.card = k → ∃ x,
        IsKCubeOff S k (cube D x) ∧ Relation.ReflTransGen (FacetAdj S k) C₀ (cube D x)) := by
  sorry

end OMA.S_mo_285963
