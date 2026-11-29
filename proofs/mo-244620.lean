import OMAStatements.S_mo_244620
import Mathlib

open OMA.S_mo_244620

namespace Proof_mo_244620

theorem main : ∀ (K : Type*) [Field K] (c : K), c ≠ 0 →
    let L := TensorProduct.map (shift K c) (shift K c)
    let T := (TensorProduct.comm K (Plane K) (Plane K)).toLinearMap
    L ≠ 0 ∧ braid K L ∧ (∀ m : ℕ, L^(2+m) = T^m * L^2) ∧
    (∀ b : Module.Basis (Fin 4) K (Square K), ¬ ∃ f : Fin 4 → Fin 4, ∀ i, L (b i) = b (f i)) := by
  intro K _ c hc
  dsimp only
  let A := shift K c
  let L := TensorProduct.map A A
  have hA (v : Plane K) : A (A v) = 0 := by simp [A,shift]
  have sq : L^2 = 0 := by
    apply TensorProduct.ext'
    intro x y
    simp [L,pow_two,Module.End.mul_apply,hA]
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    let e : Plane K := (1,0)
    let s := LinearMap.snd K K K
    let obs := (TensorProduct.lid K K).toLinearMap.comp (TensorProduct.map s s)
    have z := congrArg (fun M : Module.End K (Square K) =>
      obs (M (TensorProduct.tmul K e e))) h
    simpa [obs,s,e,shift,hc] using z
  · apply TensorProduct.ext_threefold
    intro x y z
    simp [braid,LinearMap.comp_apply,shift, ← Prod.zero_eq_mk]
  · intro m
    change L^(2+m) = _ * L^2
    rw [pow_add,sq,zero_mul,mul_zero]
  · rintro b ⟨f,hf⟩
    have h := congrArg (fun M : Module.End K (Square K) => M (b 0)) sq
    change L (L (b 0)) = 0 at h
    change ∀ i, L (b i) = b (f i) at hf
    rw [hf,hf] at h
    exact b.ne_zero _ h

end Proof_mo_244620

theorem OMA.solution : type_of% @OMA.S_mo_244620.main := Proof_mo_244620.main
