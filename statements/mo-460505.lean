import Mathlib

/-!
# MathOverflow 460505: existence of a finite 3-dimensional balanced Lobachevsky space

Source: https://mathoverflow.net/questions/460505
Credit: Sudharsan Rajendiran

A linear space `(S, L)` is a set `S` with a family `L` of subsets (lines) such that any two
distinct points lie on a unique line `xy`. The hull of `A` is the smallest superset of `A`
containing the line `xy` whenever it contains distinct `x, y`. A plane is the hull of three
distinct non-collinear points; `S` is a 3-dimensional space if it is the hull of four distinct
points that are neither collinear nor planar. It is balanced if all lines have the same size and
all planes have the same size, and Lobachevsky if for every plane `P`, line `ℓ ⊆ P` and point
`x ∈ P \ ℓ` there are at least two distinct lines `Λ` with `x ∈ Λ ⊆ P \ ℓ`. The question (with
T. Banakh) asks whether a finite 3-dimensional balanced Lobachevsky space exists. We state the
positive answer.

Conventions: `S` is a finite type. As usual for linear spaces, every line has at least two
points (otherwise one-point lines would make the Lobachevsky condition trivial). Points are
collinear if some line contains all of them; the four points spanning `S` are required to lie
on no common line and in no common plane. Sizes are `Set.ncard`.
-/

namespace OMA.S_mo_460505

variable {S : Type}

/-- `(S, L)` is a linear space: lines have at least two points, and two distinct points lie on
a unique line. -/
def IsLinearSpace (L : Set (Set S)) : Prop :=
  (∀ ℓ ∈ L, ∃ x ∈ ℓ, ∃ y ∈ ℓ, x ≠ y) ∧
    ∀ x y : S, x ≠ y → ∃! ℓ, ℓ ∈ L ∧ x ∈ ℓ ∧ y ∈ ℓ

/-- `C` is closed: it contains every line through two of its distinct points. -/
def IsClosed (L : Set (Set S)) (C : Set S) : Prop :=
  ∀ ℓ ∈ L, ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ∈ ℓ → y ∈ ℓ → ℓ ⊆ C

/-- The hull of `A`: the smallest closed superset of `A`. -/
def hull (L : Set (Set S)) (A : Set S) : Set S :=
  ⋂₀ {C | A ⊆ C ∧ IsClosed L C}

/-- Some line contains all points of `A`. -/
def Collinear (L : Set (Set S)) (A : Set S) : Prop := ∃ ℓ ∈ L, A ⊆ ℓ

/-- `P` is a plane: the hull of three distinct non-collinear points. -/
def IsPlane (L : Set (Set S)) (P : Set S) : Prop :=
  ∃ x y z : S, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ Collinear L {x, y, z} ∧ P = hull L {x, y, z}

/-- The whole space is the hull of four distinct points lying on no common line and in no
common plane. -/
def IsThreeDim (L : Set (Set S)) : Prop :=
  ∃ x y z w : S, [x, y, z, w].Nodup ∧ ¬ Collinear L {x, y, z, w} ∧
    (∀ P, IsPlane L P → ¬ ({x, y, z, w} : Set S) ⊆ P) ∧ hull L {x, y, z, w} = Set.univ

/-- All lines have the same size and all planes have the same size. -/
def IsBalanced (L : Set (Set S)) : Prop :=
  (∀ ℓ ∈ L, ∀ ℓ' ∈ L, ℓ.ncard = ℓ'.ncard) ∧
    ∀ P Q, IsPlane L P → IsPlane L Q → P.ncard = Q.ncard

/-- Lobachevsky condition: through a point of a plane off a line of that plane there are two
distinct lines of the plane missing the given line. -/
def IsLobachevsky (L : Set (Set S)) : Prop :=
  ∀ P, IsPlane L P → ∀ ℓ ∈ L, ℓ ⊆ P → ∀ x ∈ P \ ℓ,
    ∃ Λ₁ ∈ L, ∃ Λ₂ ∈ L, Λ₁ ≠ Λ₂ ∧ x ∈ Λ₁ ∧ x ∈ Λ₂ ∧ Λ₁ ⊆ P \ ℓ ∧ Λ₂ ⊆ P \ ℓ

theorem main :
    ∃ (T : Type) (_ : Fintype T) (L : Set (Set T)),
      IsLinearSpace L ∧ IsThreeDim L ∧ IsBalanced L ∧ IsLobachevsky L := by
  sorry

end OMA.S_mo_460505
