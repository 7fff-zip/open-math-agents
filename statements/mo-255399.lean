import Mathlib

namespace OMA.S_mo_255399

/-- MathOverflow 255399, "What does equality modulo `p` of `p`-adic linear groups imply?"
https://mathoverflow.net/questions/255399

Let `η : GL_n(ℤ_p) → GL_n(𝔽_p)` be coordinate-wise reduction. Suppose `G, H ≤ GL_n(ℤ_p)` are
closed (for the `p`-adic topology) and infinite subgroups with `η(G) = η(H)`.
The asker asks: "Can it be proved for example that in such a case `G` and `H` are
commensurable?"

We state that claim. `G` and `H` are commensurable when `G ∩ H` has finite index in both `G`
and `H`, i.e. `G.relIndex H ≠ 0` (the index of `G ⊓ H` in `H`) and `H.relIndex G ≠ 0`
(`relIndex` is `0` exactly when the index is infinite). -/
theorem main : ∀ (n p : ℕ) [Fact p.Prime] (G H : Subgroup (GL (Fin n) ℤ_[p])),
    IsClosed (G : Set (GL (Fin n) ℤ_[p])) → IsClosed (H : Set (GL (Fin n) ℤ_[p])) →
    (G : Set (GL (Fin n) ℤ_[p])).Infinite → (H : Set (GL (Fin n) ℤ_[p])).Infinite →
    G.map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := p))) =
      H.map (Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := p))) →
    G.relIndex H ≠ 0 ∧ H.relIndex G ≠ 0 := by
  sorry

end OMA.S_mo_255399
