import Mathlib

/-! # Colored Motzkin paths and OEIS A107267

Paul Barry identified the step colors in 2005. Seiichi Manyama recorded
the equivalent Catalan sum in 2019.
-/

namespace OMA.S_oeis_a107267

/-- The coefficient formula defining the square array in A107267. -/
def entry (colors n : Nat) : Nat :=
  ∑ i ∈ Finset.range (n+1), colors^i *
    (n.choose i * (i+1).choose (n-i+1)/(i+1))

/-- A colored Motzkin path of length n. Record the positions of its
nonhorizontal steps, their Dyck word in left-to-right order, and the
colors on horizontal and up steps in left-to-right order. A skeleton
of semilength j uses 2j positions and leaves n-j steps to color. -/
abbrev ColoredPath (colors n : Nat) :=
  Σ j : Fin (n+1), {p : Finset (Fin n) // p.card=2*j.val} ×
    {w : DyckWord // w.semilength=j.val} × (Fin (n-j.val) → Fin colors)

theorem main : ∀ colors n : Nat, Fintype.card (ColoredPath colors n)=entry colors n := by
  sorry

end OMA.S_oeis_a107267
