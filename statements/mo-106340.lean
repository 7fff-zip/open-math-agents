import Mathlib

/-!
# Finding a vector of minimum height in a rational lattice

Source: https://mathoverflow.net/questions/106340

The basis columns may span a proper subspace. The search is for nonzero
vectors, and starts with the first basis vector as an upper bound.
It returns all minimum-height vectors.
-/

open Matrix
open scoped BigOperators

namespace OMA.S_mo_106340

def height {n : ℕ} (v : Fin n → ℚ) : ℕ :=
  ∑ i, max (v i).num.natAbs (v i).den

def boundedRationals (H : ℕ) : Finset ℚ :=
  ((Finset.range (2 * H + 1)).product (Finset.range H)).image
    (fun p : ℕ × ℕ => ((p.1 : ℚ) - H) / (p.2 + 1))

def coordinateMap {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℚ) :
    Matrix (Fin r) (Fin n) ℚ :=
  let G := Bᵀ * B
  (G.det⁻¹ • G.adjugate) * Bᵀ

def candidates {n r : ℕ} (B : Matrix (Fin n) (Fin (r + 1)) ℚ) :
    Finset (Fin n → ℚ) :=
  let H := height (B *ᵥ Pi.single 0 1)
  let C := coordinateMap B
  (Fintype.piFinset (fun _ : Fin n => boundedRationals H)).filter
    (fun v => v ≠ 0 ∧ B *ᵥ (C *ᵥ v) = v ∧ ∀ i, ((C *ᵥ v) i).den = 1)

def optimizers {n r : ℕ} (B : Matrix (Fin n) (Fin (r + 1)) ℚ) :
    Finset (Fin n → ℚ) :=
  let vs := candidates B
  let hs := vs.image height
  if h : hs.Nonempty then vs.filter (fun v => height v = hs.min' h) else ∅

def inLattice {n r : ℕ} (B : Matrix (Fin n) (Fin r) ℚ) (v : Fin n → ℚ) : Prop :=
  ∃ z : Fin r → ℤ, B *ᵥ (fun i => (z i : ℚ)) = v

theorem main :
    ∀ (n r : ℕ) (B : Matrix (Fin n) (Fin (r + 1)) ℚ),
      Function.Injective B.mulVec →
        (optimizers B).Nonempty ∧
        ∀ v, v ∈ optimizers B ↔
          v ≠ 0 ∧ inLattice B v ∧
            ∀ w, w ≠ 0 → inLattice B w → height v ≤ height w := by sorry

end OMA.S_mo_106340
