import Mathlib

/-!
# A277316: encodings of Stern polynomials at prime indices.

Source: https://oeis.org/A277316
Credit: @Aryan-Poonacha

A206284 uses polynomials with nonnegative coefficients and tests
irreducibility over the rationals, as in its PARI program. The term 9,
which encodes 2X, illustrates the convention. Indices below start at zero.
The recursion keeps B(n) and B(n+1) together.
-/

namespace OMA.S_oeis_a277316

open Polynomial

noncomputable def sternPair : ℕ → Polynomial ℕ × Polynomial ℕ
  | 0 => (0,1)
  | n+1 =>
    let ab := sternPair ((n+1)/2)
    if (n+1)%2 = 0 then (X*ab.1, ab.1+ab.2) else (ab.1+ab.2, X*ab.2)
termination_by n => n
decreasing_by omega

noncomputable def encode (f : Polynomial ℕ) : ℕ :=
  ∏ i ∈ f.support, (Nat.nth Nat.Prime i)^(f.coeff i)

def irreducibleQ (f : Polynomial ℕ) : Prop := Irreducible (f.map (Nat.castRingHom ℚ))

def goodIndex (n : ℕ) : Prop := irreducibleQ (sternPair n).1

def inA206284 (v : ℕ) : Prop := ∃ f : Polynomial ℕ, irreducibleQ f ∧ encode f = v

noncomputable def primeTerms (i : ℕ) : ℕ := encode (sternPair (Nat.nth Nat.Prime i)).1

noncomputable def irredTerms (i : ℕ) : ℕ := encode (sternPair (Nat.nth goodIndex i)).1

theorem main : (∀ p : ℕ, p.Prime → goodIndex p) →
    (∀ i : ℕ, inA206284 (primeTerms i)) ∧
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ i : ℕ, primeTerms i = irredTerms (j i) := by
  sorry

end OMA.S_oeis_a277316
