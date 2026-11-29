import Mathlib

/-!
# A214808: Kostant partition function P(2*rho) for root system A_n.

Source: https://oeis.org/A214808
Credit: @Aryan-Poonacha

The arcs of the transitive tournament index the positive roots e_i - e_j.
The reflexive flow polytope uses the canonical weight, the incidence of the
all-ones flow (Gallardo and McKenzie, arXiv:1811.01993, equation (5)).
Translating that interior flow to the origin gives circulations with each
coordinate at least -1. Its lattice points are the integral such flows.
-/

namespace OMA.S_oeis_a214808

abbrev Arc (n : ℕ) := {e : Fin (n+1) × Fin (n+1) // e.1 < e.2}

def positiveRoot {n : ℕ} (e : Arc n) (i : Fin (n+1)) : ℤ :=
  (if e.1.1 = i then 1 else 0) - (if e.1.2 = i then 1 else 0)

def Partitions (n : ℕ) :=
  {m : Arc n → ℕ // ∀ i, ∑ e, (m e : ℤ) * positiveRoot e i = ∑ e : Arc n, positiveRoot e i}

def LatticePoints (n : ℕ) :=
  {z : Arc n → ℤ // (∀ e, -1 ≤ z e) ∧ ∀ i : Fin (n+1),
    (∑ e : Arc n, if e.1.1 = i then z e else 0) =
    (∑ e : Arc n, if e.1.2 = i then z e else 0)}

theorem main : ∀ n : ℕ, Cardinal.mk (Partitions n) = Cardinal.mk (LatticePoints n) := by
  sorry

end OMA.S_oeis_a214808
