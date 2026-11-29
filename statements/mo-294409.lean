import Mathlib

namespace OMA.S_mo_294409

/-- Transfinite powers of an ideal, as in the question: `I^0 = R` (so `I^1 = I`),
`I^(α+1) = I * I^α`, and `I^λ = ⋂_{β<λ} I^β` at limit ordinals `λ`. -/
noncomputable def tpow {R : Type} [CommRing R] (I : Ideal R) (α : Ordinal.{0}) : Ideal R :=
  Ordinal.limitRecOn α ⊤ (fun _ J => I * J) (fun β _ f => ⨅ (γ : Ordinal.{0}) (h : γ < β), f γ h)

/-- MathOverflow 294409, "Do the transfinite powers of an ideal in the radical always reach 0?"
https://mathoverflow.net/questions/294409

Let `R` be a commutative ring and `I ⊆ rad(R)` an ideal contained in the Jacobson radical.
The asker asks whether the transfinite powers `I^α` (defined above) must reach `0` for some
ordinal `κ`. We state the asker's claim "for every commutative ring `R` and every ideal
`I ≤ jacobson ⊥`, some transfinite power `I^κ` is `⊥`". (The powers decrease, so reaching `⊥`
at some `κ` is the same as being `⊥` for all sufficiently large `κ`.) -/
theorem main : ∀ (R : Type) [CommRing R] (I : Ideal R),
    I ≤ Ideal.jacobson ⊥ → ∃ κ : Ordinal.{0}, tpow I κ = ⊥ := by
  sorry

end OMA.S_mo_294409
