import Mathlib

/-!
# MathOverflow 508521: Sol LeWitt's 122 incomplete open cubes

Source: https://mathoverflow.net/questions/508521 (CC BY-SA).

Question: the minimalist artist Sol LeWitt found all 122 "incomplete open cubes". In mathematical
terms these are subsets of the edges of a cube that are incomplete (not the whole cube), properly
three-dimensional (they contain an edge in every direction) and connected, considered up to
rotations (orientation-preserving symmetries of the cube). Is there a slick argument verifying
that LeWitt's count of 122 is correct?

Formalization notes:
* The mathematical content of the question is the count itself, which is what `main` states.
* The cube has vertex set {0,1}^3, modelled as `Fin 3 → Bool`; its edges are the two-element sets
  {u, v} of vertices differing in exactly one coordinate (`edges`, twelve of them). An edge points
  in direction i when its two vertices differ in coordinate i.
* A set S of edges is connected (`Conn`) when it is nonempty and every proper nonempty part of S
  contains an edge sharing a vertex with an edge of S outside that part.
* `IOC S`: S is a set of edges of the cube, S is not all of `edges`, S contains an edge in each of
  the three directions, and S is connected.
* The symmetries of the cube {0,1}^3 are the maps v ↦ (v (π i) xor s i)_i for a permutation π of
  the coordinates and a set s of coordinates to flip; as a linear map of the cube centred at the
  origin its determinant is sign(π) * (-1)^|s|, so the rotations are those with
  sign(π) = (-1)^|s| (`IsRot`). Two edge sets are congruent (`Congr`) when a rotation carries one
  to the other.
* `main`: the number of congruence classes of incomplete open cubes (the number of distinct sets
  {T | T is an incomplete open cube congruent to S}, S an incomplete open cube) is 122.
-/

namespace OMA.S_mo_508521

open Finset

/-- The vertices of the cube {0,1}^3. -/
abbrev Vertex := Fin 3 → Bool

/-- `u` and `v` are joined by an edge: they differ in exactly one coordinate. -/
def Adj (u v : Vertex) : Prop := (univ.filter (fun i => u i ≠ v i)).card = 1

instance (u v : Vertex) : Decidable (Adj u v) := by unfold Adj; infer_instance

/-- The twelve edges of the cube, as two-element sets of vertices. -/
def edges : Finset (Finset Vertex) :=
  ((univ : Finset (Vertex × Vertex)).filter (fun p => Adj p.1 p.2)).image (fun p => {p.1, p.2})

/-- The edge `e` points in direction `i`. -/
def Dir (e : Finset Vertex) (i : Fin 3) : Prop := ∃ u ∈ e, ∃ v ∈ e, u i ≠ v i

instance (e : Finset Vertex) (i : Fin 3) : Decidable (Dir e i) := by unfold Dir; infer_instance

/-- The edge set `S` is connected. -/
def Conn (S : Finset (Finset Vertex)) : Prop :=
  S.Nonempty ∧ ∀ T ∈ S.powerset, T.Nonempty → T ≠ S → ∃ e ∈ T, ∃ f ∈ S, f ∉ T ∧ (e ∩ f).Nonempty

instance (S : Finset (Finset Vertex)) : Decidable (Conn S) := by unfold Conn; infer_instance

/-- `S` is an incomplete open cube. -/
def IOC (S : Finset (Finset Vertex)) : Prop :=
  S ⊆ edges ∧ S ≠ edges ∧ (∀ i : Fin 3, ∃ e ∈ S, Dir e i) ∧ Conn S

instance (S : Finset (Finset Vertex)) : Decidable (IOC S) := by unfold IOC; infer_instance

/-- The symmetry of the cube permuting coordinates by `π` and flipping the coordinates in `s`. -/
def rot (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) (v : Vertex) : Vertex := fun i => xor (v (π i)) (s i)

/-- The symmetry `rot π s` is a rotation (orientation preserving). -/
def IsRot (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Prop :=
  Equiv.Perm.sign π = (-1) ^ (univ.filter (fun i => s i = true)).card

instance (π : Equiv.Perm (Fin 3)) (s : Fin 3 → Bool) : Decidable (IsRot π s) := by
  unfold IsRot; infer_instance

/-- The edge sets `S` and `T` are congruent under a rotation of the cube. -/
def Congr (S T : Finset (Finset Vertex)) : Prop :=
  ∃ π : Equiv.Perm (Fin 3), ∃ s : Fin 3 → Bool, IsRot π s ∧ T = S.image (fun e => e.image (rot π s))

instance (S T : Finset (Finset Vertex)) : Decidable (Congr S T) := by unfold Congr; infer_instance

/-- The incomplete open cubes. -/
def iocs : Finset (Finset (Finset Vertex)) := edges.powerset.filter IOC

/-- LeWitt's count: there are 122 incomplete open cubes up to rotation. -/
theorem main : (iocs.image (fun S => iocs.filter (Congr S))).card = 122 := by
  sorry

end OMA.S_mo_508521
