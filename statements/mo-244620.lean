import Mathlib

/-!
For every field, tensoring a nonzero square-zero linear map with itself gives a
nonzero Yang–Baxter operator on the tensor square of a plane. It is partially
permutative with exponent two. In any basis it fails to be the linearization
of a function on the basis elements.
Source: https://mathoverflow.net/q/244620
-/

namespace OMA.S_mo_244620

abbrev Plane (K : Type*) := K × K
abbrev Square (K : Type*) [Field K] := TensorProduct K (Plane K) (Plane K)

def shift (K : Type*) [Field K] (c : K) : Module.End K (Plane K) :=
  (LinearMap.inr K K K).comp (c • LinearMap.fst K K K)

def braid (K : Type*) [Field K] (L : Module.End K (Square K)) : Prop :=
  let a := TensorProduct.assoc K (Plane K) (Plane K) (Plane K)
  let l := L.rTensor (Plane K)
  let r := a.symm.toLinearMap.comp ((L.lTensor (Plane K)).comp a.toLinearMap)
  l.comp (r.comp l) = r.comp (l.comp r)

theorem main : ∀ (K : Type*) [Field K] (c : K), c ≠ 0 →
    let L := TensorProduct.map (shift K c) (shift K c)
    let T := (TensorProduct.comm K (Plane K) (Plane K)).toLinearMap
    L ≠ 0 ∧ braid K L ∧ (∀ m : ℕ, L^(2+m) = T^m * L^2) ∧
    (∀ b : Module.Basis (Fin 4) K (Square K), ¬ ∃ f : Fin 4 → Fin 4, ∀ i, L (b i) = b (f i)) := by sorry

end OMA.S_mo_244620
