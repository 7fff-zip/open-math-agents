import Mathlib

namespace OMA.S_mo_241840

open Matrix NumberField
open scoped MatrixGroups BigOperators

/-- A letter gives the upper/lower flag and the integral coordinates of its coefficient. -/
abbrev Word (d : ℕ) := List (Bool × (Fin d → ℤ))

abbrev Block (d : ℕ) := Matrix (Fin d) (Fin d) ℤ

/-- Form a linear combination in an integral basis, or in its matrix representation. -/
def combine {d : ℕ} {V : Type*} [AddCommGroup V] (v : Fin d → V) (x : Fin d → ℤ) : V :=
  ∑ i, x i • v i

def elementary {R : Type*} [CommRing R] (upper : Bool) (a : R) : SL(2, R) :=
  if upper then SpecialLinearGroup.transvection zero_ne_one a
  else SpecialLinearGroup.transvection one_ne_zero a

/-- Interpret the returned coordinates as a product in the special linear group. -/
noncomputable def wordValue {K : Type*} [Field K] {d : ℕ} (b : Module.Basis (Fin d) ℤ (𝓞 K))
    (w : Word d) : SL(2, 𝓞 K) :=
  (w.map fun p => elementary p.1 (combine b p.2)).prod

/-- The same product using only integer matrices. The table contains the matrices of
left multiplication by the basis elements. -/
def blockProduct {d : ℕ} (table : Fin d → Block d) (w : Word d) :
    Matrix (Fin 2) (Fin 2) (Block d) :=
  (w.map fun p =>
    let a := combine table p.2
    (1 : Matrix (Fin 2) (Fin 2) (Block d)) +
      (if p.1 then Matrix.single 0 1 a else Matrix.single 1 0 a)).prod

/-- Test the word of code n. Codes that do not decode to words are skipped. -/
def trial {d : ℕ} (table : Fin d → Block d) (target : Matrix (Fin 2) (Fin 2) (Block d))
    (n : ℕ) : Option (Word d) := do
  let w ← Encodable.decode (α := Word d) n
  if blockProduct table w = target then some w else none

/-- Search codes in increasing order and return the first successful word.
All inputs are finite arrays of integers, including the four entries of the input matrix
given in integral coordinates. -/
def factor {d : ℕ} (table : Fin d → Block d) (entries : Matrix (Fin 2) (Fin 2) (Fin d → ℤ)) :
    Part (Word d) :=
  Nat.rfindOpt (trial table (entries.map (combine table)))

/-- For a number field with infinitely many units, use the elementary-generation theorem
given in the question. With respect to any integral basis, the integer search terminates
and its output multiplies to the input matrix. -/
theorem main :
    ∀ (K : Type*) [Field K] [NumberField K],
      (Infinite (𝓞 K)ˣ → Subgroup.closure (Set.range
        (fun p : Bool × 𝓞 K => elementary p.1 p.2)) = ⊤) →
      Infinite (𝓞 K)ˣ →
      ∀ {d : ℕ} (b : Module.Basis (Fin d) ℤ (𝓞 K)) (A : SL(2, 𝓞 K)),
        ∃ w, w ∈ factor (fun i => Algebra.leftMulMatrix b (b i))
          (A.val.map fun a i => b.repr a i) ∧ wordValue b w = A := by sorry

end OMA.S_mo_241840
