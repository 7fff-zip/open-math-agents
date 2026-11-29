import Mathlib

/-!
# Verifying the isomorphism `W(𝔽_p) ≅ ℤ_p`, for `W` the Witt vector functor

Source: https://mathoverflow.net/questions/510592

Status: MathOverflow 510592 had no answers in the catalogue snapshot. `main` is the isomorphism
the question asks to verify.

Question (Mikkel, MathOverflow 510592, 2026; CC BY-SA 4.0). In Kedlaya's lecture notes on
prismatic cohomology we have the following result (3.3.2): if `A` is a perfect ring of
characteristic `p`, then `W(A)` is `p`-torsion-free and `p`-adically complete and
`W(A)/(p) ≅ A`. As an example he claims `W(𝔽_p) ≅ ℤ_p`. I want to verify this isomorphism.
[The asker then describes an attempted route through Serre's characterization of complete
absolutely unramified discrete valuation rings, and asks for help with it or for alternative ways
to prove the isomorphism.]

Formalization notes:
* `W(𝔽_p)` is the ring `WittVector p (ZMod p)` of `p`-typical Witt vectors over `𝔽_p = ZMod p`,
  and `ℤ_p` is the ring `PadicInt p` of `p`-adic integers.
* `≅` is read as an isomorphism of rings.
-/

namespace OMA.S_mo_510592

/-- For every prime `p`, the Witt vectors of `𝔽_p` form a ring isomorphic to `ℤ_p`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], Nonempty (WittVector p (ZMod p) ≃+* PadicInt p) := by
  sorry

end OMA.S_mo_510592
