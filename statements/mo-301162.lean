import Mathlib

/-!
# Two-step centraliser of a p-group of maximal class of order p^4

Source: https://mathoverflow.net/questions/301162

Question (MathOverflow 301162). Let `G` be a `p`-group of maximal class and order `p^4`,
with `p` odd. Is its two-step centraliser `G_1 = C_G([G,G])` always isomorphic to
`C_{p^2} × C_p`?

Conventions:
* A group of order `p^4` has maximal class when its nilpotency class is `3`, i.e. the
  lower central series satisfies `γ_4(G) = 1` and `γ_3(G) ≠ 1`. In Mathlib indexing,
  `(⊤ : Subgroup G).lowerCentralSeries 0 = ⊤`, so this reads
  `(⊤ : Subgroup G).lowerCentralSeries 3 = ⊥` and `(⊤ : Subgroup G).lowerCentralSeries 2 ≠ ⊥`.
* `[G,G]` is `commutator G`, and `G_1` is `Subgroup.centralizer` of its carrier.
* `C_{p^2} × C_p` is `Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p)`.
-/

namespace OMA.S_mo_301162

/-- Every group of order `p^4` (`p` an odd prime) of nilpotency class `3` has
`C_G([G,G]) ≅ C_{p^2} × C_p`. -/
theorem main :
    ∀ (p : ℕ), p.Prime → p ≠ 2 →
      ∀ (G : Type) [Group G] [Finite G], Nat.card G = p ^ 4 →
        (⊤ : Subgroup G).lowerCentralSeries 3 = ⊥ →
          (⊤ : Subgroup G).lowerCentralSeries 2 ≠ ⊥ →
          Nonempty (Subgroup.centralizer ((commutator G : Subgroup G) : Set G) ≃*
            (Multiplicative (ZMod (p ^ 2)) × Multiplicative (ZMod p))) := by
  sorry

end OMA.S_mo_301162
