import OMAStatements.S_mo_356418
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Data.Rat.Defs

open CategoryTheory MonoidalCategory

namespace OMA.P_mo_356418

abbrev A : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℕ → ℚ)
abbrev B : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ℤ × (ℕ → ℚ))

/-- `f ↦ (0, f)`. -/
def mA : (ℕ → ℚ) →ₗ[ℤ] ℤ × (ℕ → ℚ) := LinearMap.inr ℤ ℤ (ℕ → ℚ)

/-- `(z, f) ↦ (z, f 0, f 1, ...)`. -/
def mB : ℤ × (ℕ → ℚ) →+ (ℕ → ℚ) where
  toFun p := fun n => Nat.casesOn n (p.1 : ℚ) p.2
  map_zero' := by
    funext n; cases n <;> simp
  map_add' p q := by
    funext n; cases n <;> simp

lemma mA_inj : Function.Injective mA := LinearMap.inr_injective

lemma mB_inj : Function.Injective mB := by
  rintro ⟨a, f⟩ ⟨b, g⟩ h
  have h0 : (a : ℚ) = b := congrFun h 0
  have hs : ∀ n, f n = g n := fun n => congrFun h (n + 1)
  simp only [Prod.mk.injEq]
  exact ⟨by exact_mod_cast h0, funext hs⟩

lemma A_div (x : ℕ → ℚ) : ∃ y : ℕ → ℚ, (2 : ℤ) • y = x :=
  ⟨fun n => x n / 2, by funext n; simp; ring⟩

lemma B_not_div : ¬ ∃ y : ℤ × (ℕ → ℚ), (2 : ℤ) • y = ((1 : ℤ), (0 : ℕ → ℚ)) := by
  rintro ⟨⟨a, f⟩, h⟩
  have h1 := congrArg Prod.fst h
  simp at h1
  omega

lemma not_iso : ¬ Nonempty (A ≅ B) := by
  rintro ⟨e⟩
  let L := e.toLinearEquiv
  obtain ⟨y, hy⟩ := A_div (L.symm ((1 : ℤ), (0 : ℕ → ℚ)))
  apply B_not_div
  refine ⟨L y, ?_⟩
  rw [← L.map_smul, hy, L.apply_symm_apply]

end OMA.P_mo_356418

open OMA.P_mo_356418 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356418.main) := by
  intro h
  apply not_iso
  refine h (ModuleCat.{0} ℤ) (fun X => ⟨(MonoidalClosed.unitNatIso.app X).symm⟩) A B
    (ModuleCat.ofHom mA) (ModuleCat.ofHom mB.toIntLinearMap) ?_ ?_
  · rw [ModuleCat.mono_iff_injective]; exact mA_inj
  · rw [ModuleCat.mono_iff_injective]; exact mB_inj
