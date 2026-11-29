import Mathlib

/-!
# Yetter--Drinfeld Modules and Braidings

Source: https://mathoverflow.net/questions/70670
Credit: @xor2k

The question reads:
  Let $H$ be a Hopf algebra, $M$ a right $H$-comodule for a coaction $\Delta_R$, and
  $\triangleleft$ a right $H$-action on $M$ such that $M$ is a Yetter--Drindfeld module. We know
  from general theory that we have a corresponding braiding
  $$ \sigma: M \to M, ~~~~~~~~~~ m \otimes n \mapsto n_{(0)} \otimes (m \triangleleft n_{(1)}), $$
  where $n_{(0)} \otimes n_{(1)}$ is the image of $n$ under $\Delta_R$.
  Questions:
  (1) Can there exist another right action giving $M$ (still endowed with $\Delta_R$) the
  structure of a Yetter--Drinfeld module and producing the same braiding?
  (2) Can there exist another right coaction giving $M$ (still endowed with $\triangleleft$) the
  structure of a Yetter--Drinfeld module and producing the same braiding?
  (3) Do the answers to these questions change if $M$ is assumed to be finite dimensional?

What is stated: the answer YES to (1) and to (2), each witnessed by a finite dimensional
Yetter--Drinfeld module. This also answers (3) (the answers do not change for finite dimensional
`M`).

Conventions:
* `H` is a Hopf algebra over a field `k` (Mathlib `HopfAlgebra k H`), `M` a `k`-vector space;
  all tensor products are over `k`. `Coalgebra.comul` is the comultiplication `h ↦ h_(1) ⊗ h_(2)`,
  `Coalgebra.counit` the counit.
* A right coaction is a linear map `δ : M → M ⊗ H`, `m ↦ m_(0) ⊗ m_(1)`, that is coassociative,
  `(δ ⊗ id) ∘ δ = (id ⊗ Δ) ∘ δ` (up to the associator), and counital, `(id ⊗ ε) ∘ δ = id`
  (up to `M ⊗ k ≅ M`).
* A right action is a linear map `act : M ⊗ H → M`, `m ⊗ h ↦ m ◁ h`, with
  `(m ◁ h) ◁ h' = m ◁ (h h')` and `m ◁ 1 = m`.
* Yetter--Drinfeld compatibility (right-right version, in its standard antipode-free form):
  `m_(0) ◁ h_(1) ⊗ m_(1) h_(2) = (m ◁ h_(2))_(0) ⊗ h_(1) (m ◁ h_(2))_(1)` for all `m`, `h`,
  written as an equality of linear maps `M ⊗ H → M ⊗ H` (`ydLeft = ydRight`). It is equivalent to
  `(m ◁ h)_(0) ⊗ (m ◁ h)_(1) = m_(0) ◁ h_(2) ⊗ S(h_(1)) m_(1) h_(3)` (`S` the antipode); for the
  group algebra `k[G]` it says `deg(m ◁ g) = g⁻¹ deg(m) g`, the condition that makes the map `σ` of
  the question satisfy the braid relation.
* The braiding is the linear map `M ⊗ M → M ⊗ M`, `m ⊗ n ↦ n_(0) ⊗ (m ◁ n_(1))` (the question
  writes `σ : M → M`; its formula is a map on `M ⊗ M`).
* Another action (coaction) means a different linear map; the same braiding means equality of the
  two linear maps `M ⊗ M → M ⊗ M`.
-/

namespace OMA.S_mo_70670

open TensorProduct

/-- `δ : M → M ⊗ H` is a right `H`-comodule structure: coassociative and counital. -/
def IsRightCoaction (k H M : Type) [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M]
    [Module k M] (δ : M →ₗ[k] M ⊗[k] H) : Prop :=
  (TensorProduct.assoc k M H H).toLinearMap ∘ₗ δ.rTensor H ∘ₗ δ =
      (Coalgebra.comul (R := k) (A := H)).lTensor M ∘ₗ δ ∧
    (TensorProduct.rid k M).toLinearMap ∘ₗ (Coalgebra.counit (R := k) (A := H)).lTensor M ∘ₗ δ =
      LinearMap.id

/-- `act : M ⊗ H → M`, `m ⊗ h ↦ m ◁ h`, is a right `H`-module structure. -/
def IsRightAction (k H M : Type) [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M]
    [Module k M] (act : M ⊗[k] H →ₗ[k] M) : Prop :=
  (∀ (m : M) (h h' : H), act (act (m ⊗ₜ h) ⊗ₜ h') = act (m ⊗ₜ (h * h'))) ∧
    ∀ m : M, act (m ⊗ₜ (1 : H)) = m

/-- `m ⊗ h ↦ m_(0) ◁ h_(1) ⊗ m_(1) h_(2)`. -/
noncomputable def ydLeft (k H M : Type) [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M]
    [Module k M] (δ : M →ₗ[k] M ⊗[k] H) (act : M ⊗[k] H →ₗ[k] M) :
    M ⊗[k] H →ₗ[k] M ⊗[k] H :=
  TensorProduct.map act (LinearMap.mul' k H) ∘ₗ
    (TensorProduct.tensorTensorTensorComm k M H H H).toLinearMap ∘ₗ
    TensorProduct.map δ (Coalgebra.comul (R := k) (A := H))

/-- `m ⊗ h ↦ (m ◁ h_(2))_(0) ⊗ h_(1) (m ◁ h_(2))_(1)`. -/
noncomputable def ydRight (k H M : Type) [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M]
    [Module k M] (δ : M →ₗ[k] M ⊗[k] H) (act : M ⊗[k] H →ₗ[k] M) :
    M ⊗[k] H →ₗ[k] M ⊗[k] H :=
  (LinearMap.mul' k H).lTensor M ∘ₗ (TensorProduct.leftComm k H M H).toLinearMap ∘ₗ
    (δ ∘ₗ act).lTensor H ∘ₗ (TensorProduct.leftComm k M H H).toLinearMap ∘ₗ
    (Coalgebra.comul (R := k) (A := H)).lTensor M

/-- `M` with the coaction `δ` and the action `act` is a (right-right) Yetter--Drinfeld module. -/
def IsYD (k H M : Type) [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M] [Module k M]
    (δ : M →ₗ[k] M ⊗[k] H) (act : M ⊗[k] H →ₗ[k] M) : Prop :=
  IsRightCoaction k H M δ ∧ IsRightAction k H M act ∧ ydLeft k H M δ act = ydRight k H M δ act

/-- The braiding `m ⊗ n ↦ n_(0) ⊗ (m ◁ n_(1))` of the question. -/
noncomputable def braiding (k H M : Type) [Field k] [Ring H] [HopfAlgebra k H] [AddCommGroup M]
    [Module k M] (δ : M →ₗ[k] M ⊗[k] H) (act : M ⊗[k] H →ₗ[k] M) :
    M ⊗[k] M →ₗ[k] M ⊗[k] M :=
  act.lTensor M ∘ₗ (TensorProduct.leftComm k M M H).toLinearMap ∘ₗ δ.lTensor M

/-- (1) and (2), with finite dimensional `M` (hence also (3)): there are a Hopf algebra `H` and a
finite dimensional `M` with one coaction and two different actions, both Yetter--Drinfeld, giving
the same braiding; and there are such `H`, `M` with one action and two different coactions, both
Yetter--Drinfeld, giving the same braiding. -/
theorem main :
    (∃ (k H M : Type) (_ : Field k) (_ : Ring H) (_ : HopfAlgebra k H) (_ : AddCommGroup M)
        (_ : Module k M), FiniteDimensional k M ∧
      ∃ (δ : M →ₗ[k] M ⊗[k] H) (act₁ act₂ : M ⊗[k] H →ₗ[k] M),
        IsYD k H M δ act₁ ∧ IsYD k H M δ act₂ ∧ act₁ ≠ act₂ ∧
          braiding k H M δ act₁ = braiding k H M δ act₂) ∧
    (∃ (k H M : Type) (_ : Field k) (_ : Ring H) (_ : HopfAlgebra k H) (_ : AddCommGroup M)
        (_ : Module k M), FiniteDimensional k M ∧
      ∃ (δ₁ δ₂ : M →ₗ[k] M ⊗[k] H) (act : M ⊗[k] H →ₗ[k] M),
        IsYD k H M δ₁ act ∧ IsYD k H M δ₂ act ∧ δ₁ ≠ δ₂ ∧
          braiding k H M δ₁ act = braiding k H M δ₂ act) := by
  sorry

end OMA.S_mo_70670
