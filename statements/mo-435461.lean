import Mathlib

/-!
# Finite dimensional unitary representations of the discrete Heisenberg group

Source: https://mathoverflow.net/questions/435461
Credit: @xor2k

The question (MathOverflow 435461) reads:
  Let $H(\mathbb{Z})$ be the discrete Heisenberg group. What are the finite dimensional
  irreducible unitary representations of $H(\mathbb{Z})$? Do they all arise from the
  coordinate-wise quotient map to a Heisenberg group over a finite field
  $H(\mathbb{Z}) \to H(\mathbb{F}_p)$?

What is stated: the yes-or-no question (the second sentence). The first sentence asks for a
classification and is not stated. `main` is the claim that the answer is yes: every
finite-dimensional irreducible unitary representation of H(ℤ) is of the form σ ∘ q_p for some
prime p and some unitary representation σ of H(𝔽_p), where q_p : H(ℤ) → H(𝔽_p) reduces every
coordinate mod p. The answer is no (the proof file is a disproof): the 4-dimensional irreducible
representation of H(ℤ) on ℂ^(ℤ/4) given by (ρ(x, y, z) f)(k) = i^(z + y k) f(k + x) is a
counterexample, because the central element (0, 0, 1) acts by the scalar i, whereas in any σ ∘ q_p
the element (0, 0, 1)^p = (0, 0, p) maps to the identity, and i^p ≠ 1 for every prime p. The
same counterexample also refutes the looser reading in which ρ only has to agree with some σ ∘ q_p
up to a twist by a one-dimensional character, since such twists do not change the action of the
center (this looser reading is not what is formalized). The page has no answer post that we could
consult.

Conventions:
* `Heis R` is the Heisenberg group of upper unitriangular 3 x 3 matrices over the commutative ring
  `R`, written as triples ⟨x, y, z⟩ for the matrix with rows (1, x, z), (0, 1, y), (0, 0, 1),
  with matrix multiplication. H(ℤ) is `Heis ℤ`, H(𝔽_p) is `Heis (ZMod p)` with p prime, and the
  coordinate-wise quotient map is `Heis.map (Int.castRingHom (ZMod p))`.
* A finite-dimensional unitary representation is a group homomorphism into the unitary group of
  ℂ^ι for a finite index type ι, i.e. into `Matrix.unitaryGroup ι ℂ` (unitary matrices with respect
  to the standard inner product; every finite-dimensional unitary representation is unitarily
  equivalent to one of this form).
* Irreducible: ℂ^ι is nonzero and its only invariant subspaces are 0 and ℂ^ι.
* Arises from the quotient map: ρ factors through q_p, ρ = σ ∘ q_p. Being of this form is
  invariant under unitary equivalence (conjugating σ), so no separate up-to-isomorphism clause
  is needed.
-/

namespace OMA.S_mo_435461

/-- The Heisenberg group `H(R)` over a commutative ring `R`: the element `⟨x, y, z⟩` stands for
the upper unitriangular matrix with rows `(1, x, z)`, `(0, 1, y)`, `(0, 0, 1)`. -/
structure Heis (R : Type) [CommRing R] where
  /-- the entry in row 1, column 2 -/
  x : R
  /-- the entry in row 2, column 3 -/
  y : R
  /-- the entry in row 1, column 3 -/
  z : R

variable {R : Type} [CommRing R]

/-- Matrix multiplication: `⟨x, y, z⟩ * ⟨x', y', z'⟩ = ⟨x + x', y + y', z + z' + x * y'⟩`. -/
instance : Mul (Heis R) := ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩

/-- The identity matrix. -/
instance : One (Heis R) := ⟨⟨0, 0, 0⟩⟩

/-- The inverse matrix: `⟨x, y, z⟩⁻¹ = ⟨-x, -y, -z + x * y⟩`. -/
instance : Inv (Heis R) := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

instance : Group (Heis R) where
  mul_assoc a b c := by
    change Heis.mk (a.x + b.x + c.x) (a.y + b.y + c.y)
        (a.z + b.z + a.x * b.y + c.z + (a.x + b.x) * c.y)
      = Heis.mk (a.x + (b.x + c.x)) (a.y + (b.y + c.y))
        (a.z + (b.z + c.z + b.x * c.y) + a.x * (b.y + c.y))
    congr 1 <;> ring
  one_mul a := by
    change Heis.mk (0 + a.x) (0 + a.y) (0 + a.z + 0 * a.y) = a
    cases a
    congr 1 <;> ring
  mul_one a := by
    change Heis.mk (a.x + 0) (a.y + 0) (a.z + 0 + a.x * 0) = a
    cases a
    congr 1 <;> ring
  inv_mul_cancel a := by
    change Heis.mk (-a.x + a.x) (-a.y + a.y) (-a.z + a.x * a.y + a.z + -a.x * a.y) = Heis.mk 0 0 0
    congr 1 <;> ring

/-- The coordinate-wise map `H(R) → H(S)` induced by a ring homomorphism `R → S`. -/
def Heis.map {S : Type} [CommRing S] (f : R →+* S) : Heis R →* Heis S where
  toFun a := ⟨f a.x, f a.y, f a.z⟩
  map_one' := by
    change Heis.mk (f 0) (f 0) (f 0) = Heis.mk 0 0 0
    simp
  map_mul' a b := by
    change Heis.mk (f (a.x + b.x)) (f (a.y + b.y)) (f (a.z + b.z + a.x * b.y))
      = Heis.mk (f a.x + f b.x) (f a.y + f b.y) (f a.z + f b.z + f a.x * f b.y)
    simp

/-- A finite-dimensional unitary representation `ρ : H(ℤ) → U(ι)` is irreducible: the space
`ℂ^ι` is nonzero and its only `ρ`-invariant subspaces are `0` and the whole space. -/
def IsIrreducible {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : Heis ℤ →* Matrix.unitaryGroup ι ℂ) : Prop :=
  Nonempty ι ∧ ∀ W : Submodule ℂ (ι → ℂ),
    (∀ g, ∀ v ∈ W, Matrix.mulVec (ρ g : Matrix ι ι ℂ) v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The claim of the question: every finite-dimensional irreducible unitary representation of
`H(ℤ)` arises from the coordinate-wise quotient map `H(ℤ) → H(𝔽_p)` for some prime `p`. -/
theorem main : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : Heis ℤ →* Matrix.unitaryGroup ι ℂ), IsIrreducible ρ →
    ∃ p : ℕ, p.Prime ∧ ∃ σ : Heis (ZMod p) →* Matrix.unitaryGroup ι ℂ,
      ρ = σ.comp (Heis.map (Int.castRingHom (ZMod p))) := by
  sorry

end OMA.S_mo_435461
