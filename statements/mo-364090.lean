import Mathlib

/-!
# Can an abelian group have multiple different actions of the p-adic integers?

Source: https://mathoverflow.net/questions/364090
Credit: @xor2k

The question (MathOverflow 364090) reads:
  For a given abelian group $M$, is it possible to have several different actions of the ring of
  $p$-adic numbers $\mathbb{Z}_p$? Or is it necessarily unique when it exists?
  [...]
  (To be completely precise: by an action, I just mean a bilinear map
  $\mathbb{Z}_p \otimes_{\mathbb{Z}} M \to M$ satisfying $a \cdot (b \cdot m) = ab \cdot m$.)

What is stated: the answer YES to the first question (equivalently NO to the second), for every
prime p: there is an abelian group M carrying two different actions of the ring of p-adic
integers.

Reading choices:
* The ring is the ring of p-adic integers `ℤ_[p]` (the question writes Z_p and argues with the
  density of the integers in it), for an arbitrary prime p.
* A bilinear map from the tensor product over the integers is the same as a map
  `act : ℤ_[p] → M → M` that is additive in each argument; together with
  `act a (act b m) = act (a * b) m` this is the notion of action of the question.
* In addition we require `act 1 m = m` (a unital action, that is, a module structure). This makes
  the existence statement stronger than the literal one, so it rules out the trivial pair given by
  the zero action and a module structure.
* Two actions are different if they differ as functions, i.e. some `a • m` differs.
* The abelian group M is asked to exist in the universe `Type`.
-/

namespace OMA.S_mo_364090

/-- `act` is an action of `ℤ_[p]` on the abelian group `M` in the sense of the question:
biadditive, associative, and (reading choice) unital. -/
structure IsAction (p : ℕ) [Fact p.Prime] (M : Type) [AddCommGroup M]
    (act : ℤ_[p] → M → M) : Prop where
  add_left : ∀ (a b : ℤ_[p]) (m : M), act (a + b) m = act a m + act b m
  add_right : ∀ (a : ℤ_[p]) (m n : M), act a (m + n) = act a m + act a n
  assoc : ∀ (a b : ℤ_[p]) (m : M), act a (act b m) = act (a * b) m
  one : ∀ m : M, act 1 m = m

/-- For every prime `p` some abelian group carries two different actions of `ℤ_[p]`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], ∃ (M : Type) (_ : AddCommGroup M)
    (act₁ act₂ : ℤ_[p] → M → M), IsAction p M act₁ ∧ IsAction p M act₂ ∧ act₁ ≠ act₂ := by
  sorry

end OMA.S_mo_364090
