import Mathlib

/-! MathOverflow 424824. Parametrization of all linear square roots of cyclic
convolution, including non-convolution operators. From any seed subspace in
the doubled space, compute its invariant closure by 2n span updates. Keep
the closures on which the first projection is invertible and read their
second coordinate as a function of the first. -/
namespace OMA.S_mo_424824

abbrev V (n : ℕ) := ZMod n → ℂ

noncomputable def convolution {n : ℕ} [NeZero n] (x : V n) : Module.End ℂ (V n) where
  toFun v k := ∑ j, v j * x (k-j)
  map_add' v w := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by ext k; simp [mul_assoc, Finset.mul_sum]

noncomputable def block {n : ℕ} [NeZero n] (x : V n) : Module.End ℂ (V n × V n) :=
  (LinearMap.snd ℂ (V n) (V n)).prod ((convolution x).comp (LinearMap.fst ℂ (V n) (V n)))

def grow {n : ℕ} (H : Module.End ℂ (V n × V n)) (W : Submodule ℂ (V n × V n)) :
    ℕ → Submodule ℂ (V n × V n)
  | 0 => W
  | k+1 => grow H W k ⊔ (grow H W k).map H

def first {n : ℕ} (U : Submodule ℂ (V n × V n)) : U →ₗ[ℂ] V n :=
  (LinearMap.fst ℂ (V n) (V n)).comp U.subtype

noncomputable def readRoot {n : ℕ} (U : Submodule ℂ (V n × V n))
    (h : Function.Bijective (first U)) : Module.End ℂ (V n) :=
  ((LinearMap.snd ℂ (V n) (V n)).comp U.subtype).comp
    (LinearEquiv.ofBijective (first U) h).symm.toLinearMap

theorem main : ∀ (n : ℕ) [NeZero n] (x : V n) (T : Module.End ℂ (V n)),
    T^2 = convolution x ↔ ∃ W : Submodule ℂ (V n × V n),
      let U := grow (block x) W (2*n)
      ∃ h : Function.Bijective (first U), T = readRoot U h := by sorry

end OMA.S_mo_424824
