import OMAStatements.S_mo_401128
import Mathlib

/-!
Both Bol identities are isotopy-invariant.

Let `(α, β, γ)` be an isotopy from the loop `(L, ·, e)` to the loop `(M, ∘, e')`, and put
`f = α⁻¹ e'`, `g = β⁻¹ e'`. Then `β b = γ (f b)` and `α a = γ (a g)`.

Left Bol: with `h f = e`, the left Bol identity at `(f, h, z)` gives `h (f z) = z`, so
`γ⁻¹ (m ∘ n) = α⁻¹ m · (h · γ⁻¹ n)`. Two applications of the left Bol identity in `L`
(at `(h, α⁻¹ v, ·)` and then at `(α⁻¹ u, h (α⁻¹ v · h), ·)`) give the left Bol identity in `M`.
Right Bol: the mirror image, with `g k = e`, `(z g) k = z` and
`γ⁻¹ (m ∘ n) = (γ⁻¹ m · k) · β⁻¹ n`.
-/

open OMA.S_mo_401128

namespace OMA.MO401128

theorem left_cancel {L : Type*} {mul : L → L → L} {e : L} (hL : IsLoop mul e) {a x y : L}
    (h : mul a x = mul a y) : x = y := by
  obtain ⟨z, -, hz⟩ := hL.left_div a (mul a x)
  exact (hz x rfl).trans (hz y h.symm).symm

theorem right_cancel {L : Type*} {mul : L → L → L} {e : L} (hL : IsLoop mul e) {a x y : L}
    (h : mul x a = mul y a) : x = y := by
  obtain ⟨z, -, hz⟩ := hL.right_div a (mul x a)
  exact (hz x rfl).trans (hz y h.symm).symm

theorem left_part (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M)
    (e' : M) (α β γ : L ≃ M) (hL : IsLoop mul e) (hM : IsLoop mul' e')
    (hI : IsIsotopy mul mul' α β γ) (hB : LeftBol mul) : LeftBol mul' := by
  have hI' : ∀ x y, γ (mul x y) = mul' (α x) (β y) := hI
  have hB' : ∀ x y z, mul (mul x (mul y x)) z = mul x (mul y (mul x z)) := hB
  obtain ⟨f, hαf⟩ : ∃ f, α f = e' := ⟨α.symm e', by simp⟩
  obtain ⟨g, hβg⟩ : ∃ g, β g = e' := ⟨β.symm e', by simp⟩
  have hβ : ∀ b, β b = γ (mul f b) := by
    intro b; rw [hI', hαf, hM.one_mul]
  have hα : ∀ a, α a = γ (mul a g) := by
    intro a; rw [hI', hβg, hM.mul_one]
  obtain ⟨h, hh, -⟩ := hL.right_div f e
  have lip : ∀ z, mul h (mul f z) = z := by
    intro z
    apply left_cancel hL (a := f)
    have := hB' f h z
    rw [hh, hL.mul_one] at this
    exact this.symm
  have hβs : ∀ m, γ.symm m = mul f (β.symm m) := by
    intro m; rw [Equiv.symm_apply_eq, ← hβ, Equiv.apply_symm_apply]
  have hαs : ∀ m, γ.symm m = mul (α.symm m) g := by
    intro m; rw [Equiv.symm_apply_eq, ← hα, Equiv.apply_symm_apply]
  have key : ∀ m n : M, γ.symm (mul' m n) = mul (α.symm m) (mul h (γ.symm n)) := by
    intro m n
    rw [hβs n, lip, Equiv.symm_apply_eq, hI', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  intro u v w
  apply γ.symm.injective
  have hX : α.symm (mul' u (mul' v u)) =
      mul (α.symm u) (mul (mul h (mul (α.symm v) h)) (α.symm u)) := by
    apply right_cancel hL (a := g)
    rw [← hαs, key, key, hαs u, ← hB' h (α.symm v) (mul (α.symm u) g),
      ← hB' (α.symm u) (mul h (mul (α.symm v) h)) g]
  simp only [key]
  rw [hX, ← hB' h (α.symm v) (mul (α.symm u) (mul h (γ.symm w))),
    ← hB' (α.symm u) (mul h (mul (α.symm v) h)) (mul h (γ.symm w))]

theorem right_part (L : Type u) (M : Type v) (mul : L → L → L) (e : L) (mul' : M → M → M)
    (e' : M) (α β γ : L ≃ M) (hL : IsLoop mul e) (hM : IsLoop mul' e')
    (hI : IsIsotopy mul mul' α β γ) (hR : RightBol mul) : RightBol mul' := by
  have hI' : ∀ x y, γ (mul x y) = mul' (α x) (β y) := hI
  have hR' : ∀ x y z, mul (mul (mul z x) y) x = mul z (mul (mul x y) x) := hR
  obtain ⟨f, hαf⟩ : ∃ f, α f = e' := ⟨α.symm e', by simp⟩
  obtain ⟨g, hβg⟩ : ∃ g, β g = e' := ⟨β.symm e', by simp⟩
  have hβ : ∀ b, β b = γ (mul f b) := by
    intro b; rw [hI', hαf, hM.one_mul]
  have hα : ∀ a, α a = γ (mul a g) := by
    intro a; rw [hI', hβg, hM.mul_one]
  obtain ⟨k, hk, -⟩ := hL.left_div g e
  have rip : ∀ z, mul (mul z g) k = z := by
    intro z
    apply right_cancel hL (a := g)
    have := hR' g k z
    rw [hk, hL.one_mul] at this
    exact this
  have hβs : ∀ m, γ.symm m = mul f (β.symm m) := by
    intro m; rw [Equiv.symm_apply_eq, ← hβ, Equiv.apply_symm_apply]
  have hαs : ∀ m, γ.symm m = mul (α.symm m) g := by
    intro m; rw [Equiv.symm_apply_eq, ← hα, Equiv.apply_symm_apply]
  have key2 : ∀ m n : M, γ.symm (mul' m n) = mul (mul (γ.symm m) k) (β.symm n) := by
    intro m n
    rw [hαs m, rip, Equiv.symm_apply_eq, hI', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  intro u v w
  apply γ.symm.injective
  have hY : β.symm (mul' (mul' u v) u) =
      mul (mul (β.symm u) (mul (mul k (β.symm v)) k)) (β.symm u) := by
    apply left_cancel hL (a := f)
    rw [← hβs, key2, key2, hβs u, hR' k (β.symm v) (mul f (β.symm u)),
      hR' (β.symm u) (mul (mul k (β.symm v)) k) f]
  simp only [key2]
  rw [hY, hR' k (β.symm v) (mul (mul (γ.symm w) k) (β.symm u)),
    hR' (β.symm u) (mul (mul k (β.symm v)) k) (mul (γ.symm w) k)]

end OMA.MO401128

open OMA.MO401128 in
theorem OMA.solution : type_of% @OMA.S_mo_401128.main :=
  ⟨left_part, right_part⟩
