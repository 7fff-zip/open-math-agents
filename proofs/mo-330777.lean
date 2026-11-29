import OMAStatements.S_mo_330777
import Mathlib

local instance {K V : Type} [Field K] [AddCommGroup V] [Module K V] :
    LieRing (Module.End K V) := LieRing.ofAssociativeRing

private theorem main :
    ¬ ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
        (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (g : LieSubalgebra K (Module.End K V)) (f s n : Module.End K V),
      f ∈ g → f = s + n → Commute s n → s.IsSemisimple → IsNilpotent n →
      s ∈ g ∧ n ∈ g := by
  intro h
  let N : Module.End ℂ (ℂ × ℂ) :=
    (LinearMap.inl ℂ ℂ ℂ).comp (LinearMap.snd ℂ ℂ ℂ)
  let J : Module.End ℂ (ℂ × ℂ) := 1 + N
  let g : LieSubalgebra ℂ (Module.End ℂ (ℂ × ℂ)) :=
    { toSubmodule := Submodule.span ℂ {J}
      lie_mem' := by
        intro x y hx hy
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        simp [smul_lie, lie_smul] }
  have hJ : J ∈ g := Submodule.mem_span_singleton_self J
  have hN : IsNilpotent N := by
    refine ⟨2, ?_⟩
    apply LinearMap.ext
    intro x
    simp [N, pow_two, Module.End.mul_apply]
  have hi : (1 : Module.End ℂ (ℂ × ℂ)).IsSemisimple :=
    Module.End.isSemisimple_id
  have hmem := (h ℂ (ℂ × ℂ) g J 1 N hJ rfl (Commute.one_left N) hi hN).1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (show (1 : Module.End ℂ (ℂ × ℂ)) ∈ Submodule.span ℂ {J} from hmem)
  have he := DFunLike.congr_fun ha (0, 1)
  have ha₀ : a = 0 := by simpa [J, N] using congrArg Prod.fst he
  have ha₁ : a = 1 := by simpa [J, N] using congrArg Prod.snd he
  exact zero_ne_one (ha₀.symm.trans ha₁)

theorem OMA.solution : type_of% @OMA.S_mo_330777.main := main
