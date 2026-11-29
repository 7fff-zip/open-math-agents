import Mathlib

/-!
# OEIS A198014, the generating function for near-symmetric three-pentagon nanocones

Source: https://oeis.org/A198014
D. S. McNeil conjectured the rational generating function on 20 October 2011.
The index starts at 1 and measures the shortest side in the boundary degree
word. Reflections are identified. Brinkmann and Van Cleemput's canonical patch
classification identifies the source cones with finite plane patches containing
a pentagon on the rim. See DOI 10.1016/j.dam.2011.06.014 and Van Cleemput's
thesis, Definitions 6.2.1 and 6.2.3 and Corollary 6.3.26.
-/
namespace OMA.S_oeis_a198014
open PowerSeries

/-- Darts of a finite plane map. The root selects the exterior face. -/
structure MapData where
  size : ℕ
  flip : Equiv.Perm (Fin size)
  turn : Equiv.Perm (Fin size)
  root : Fin size

def orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (r.SameCycle d)

def orbits {k : ℕ} (r : Equiv.Perm (Fin k)) : Finset (Finset (Fin k)) :=
  Finset.univ.image (orbit r)

def face (M : MapData) := M.turn * M.flip
def outside (M : MapData) := orbit (face M) M.root
def inside (M : MapData) := (orbits (face M)).erase (outside M)
def degree (M : MapData) (d : Fin M.size) := (orbit M.turn d).card

def adjacent (M : MapData) (d e : Fin M.size) : Prop :=
  M.turn.SameCycle d e ∨ M.flip d = e

/-- Walk in the dart representation after deleting the vertex represented by v. -/
def avoiding (M : MapData) (v d e : Fin M.size) : Prop :=
  ¬ M.turn.SameCycle v d ∧ ¬ M.turn.SameCycle v e ∧ adjacent M d e

def side (s : ℕ) : List ℕ := 2 :: (List.replicate s [2,3]).flatten

def boundaryWord (M : MapData) (d : Fin M.size) : List ℕ :=
  (List.range (outside M).card).map fun j => degree M (((face M) ^ j) d)

/-- Connected, simple, 2-connected genus-zero rotation system with the prescribed
facial data. The marked outer face has a pentagon on its rim. -/
def IsPatch (word : List ℕ) (M : MapData) : Prop :=
  (∀ d, M.flip (M.flip d) = d ∧ M.flip d ≠ d) ∧
  (∀ d, ¬ M.turn.SameCycle d (M.flip d)) ∧
  (∀ d e, M.turn.SameCycle d e → M.turn.SameCycle (M.flip d) (M.flip e) → d = e) ∧
  (∀ d e, Relation.ReflTransGen (adjacent M) d e) ∧
  3 ≤ (orbits M.turn).card ∧
  (∀ v d e, ¬ M.turn.SameCycle v d → ¬ M.turn.SameCycle v e →
    Relation.ReflTransGen (avoiding M v) d e) ∧
  (orbits M.turn).card + (orbits (face M)).card = M.size / 2 + 2 ∧
  (∀ d e, (face M).SameCycle d e → M.turn.SameCycle d e → d = e) ∧
  (∀ d, degree M d = 3 ∨ (degree M d = 2 ∧ ∃ e ∈ outside M, M.turn.SameCycle d e)) ∧
  (∀ F ∈ inside M, F.card = 5 ∨ F.card = 6) ∧
  ((inside M).filter (fun F => F.card = 5)).card = 3 ∧
  (∃ d ∈ outside M, ∃ F ∈ inside M, F.card = 5 ∧ M.flip d ∈ F) ∧
  (∃ d ∈ outside M, boundaryWord M d = word ∨ boundaryWord M d = word.reverse)

/-- Relabel the darts and the exterior face, allowing a global reflection.
The particular root dart and starting corner carry no marking. -/
def Isomorphic (M N : MapData) : Prop :=
  ∃ h : Fin M.size ≃ Fin N.size, (∀ d, h (M.flip d) = N.flip (h d)) ∧
    (((∀ d, h (M.turn d) = N.turn (h d)) ∧ (face N).SameCycle (h M.root) N.root) ∨
     ((∀ d, h (M.turn d) = N.turn.symm (h d)) ∧
       (face N).SameCycle (N.flip (h M.root)) N.root))

def Classes (word : List ℕ) := Quot (fun P Q : {M : MapData // IsPatch word M} =>
  Isomorphic P.val Q.val)

def boundary (n : ℕ) := side n ++ side (n+1) ++ side (n+1)

noncomputable def series : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (Nat.card (Classes (boundary n)) : ℚ)

theorem main : (∀ n : ℕ, 0 < n → Finite (Classes (boundary n))) ∧
    series * ((1-X)^4 * (1+X)^2 * (1+X+X^2)) = (3*X^5 + 2*X^4 + 5*X^3 + 6*X^2 + 6*X + 2)*X := by
  sorry
end OMA.S_oeis_a198014
