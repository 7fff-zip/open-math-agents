import OMAStatements.S_mo_224360
import Mathlib

namespace OMA.P_mo_224360

open OMA.S_mo_224360

/-- Exponent sum of the generator `y`, reduced mod `m`. -/
noncomputable def psi {X : Type} [DecidableEq X] (y : X) (m : ℕ) :
    FreeGroup X →* Multiplicative (ZMod m) :=
  FreeGroup.lift fun x => Multiplicative.ofAdd (if x = y then (1 : ZMod m) else 0)

lemma closed_of_normal_fi {G : Type} [Group G] (K : Subgroup G) [K.Normal] [K.FiniteIndex] :
    @IsClosed G (profiniteTop G) (K : Set G) := by
  let _ := profiniteTop G
  rw [← isOpen_compl_iff]
  have : (K : Set G)ᶜ = ⋃ g ∈ (K : Set G)ᶜ, {x : G | g⁻¹ * x ∈ K} := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨x, hx, by simp⟩
    · rintro ⟨g, hg, hk⟩ hx
      apply hg
      have := K.mul_mem hx (K.inv_mem hk)
      simpa using this
  rw [this]
  refine isOpen_biUnion fun g _ => ?_
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨K, inferInstance, inferInstance, g, rfl⟩

lemma closed_ker {G : Type} [Group G] {M : Type} [Group M] [Finite M] (f : G →* M) :
    @IsClosed G (profiniteTop G) (f.ker : Set G) := by
  have : f.ker.FiniteIndex := Subgroup.finiteIndex_ker f
  exact closed_of_normal_fi f.ker

end OMA.P_mo_224360

open OMA.S_mo_224360 OMA.P_mo_224360 in
theorem OMA.solution : type_of% @OMA.S_mo_224360.main := by
  intro X _ _
  classical
  obtain ⟨hD⟩ := nonempty_denumerable X
  let e : X ≃ ℤ := (Denumerable.eqv X).trans Equiv.intEquivNat.symm
  let σ : X ≃ X := (e.trans (Equiv.addRight (1 : ℤ))).trans e.symm
  let α : FreeGroup X ≃* FreeGroup X := FreeGroup.freeGroupCongr σ
  let H : Subgroup (FreeGroup X) :=
    ⨅ (y : {y : X // e y < 0}), ⨅ (m : ℕ+), (psi (y : X) (m : ℕ)).ker
  have memH : ∀ w, w ∈ H ↔ ∀ y : X, e y < 0 → ∀ m : ℕ+, psi y (m : ℕ) w = 1 := by
    intro w
    simp only [H, Subgroup.mem_iInf, MonoidHom.mem_ker, Subtype.forall]
  have hcomp : ∀ (y : X) (m : ℕ), (psi y m).comp α.toMonoidHom = psi (σ.symm y) m := by
    intro y m
    apply FreeGroup.ext_hom
    intro x
    simp only [psi, MonoidHom.coe_comp, Function.comp_apply, FreeGroup.lift_apply_of]
    show (FreeGroup.lift _) (FreeGroup.map σ (FreeGroup.of x)) = _
    rw [FreeGroup.map.of, FreeGroup.lift_apply_of]
    congr 2
    exact propext (Equiv.eq_symm_apply σ).symm
  refine ⟨α, H, ?_, ?_⟩
  · let _ := profiniteTop (FreeGroup X)
    have : (H : Set (FreeGroup X)) =
        ⋂ (y : {y : X // e y < 0}), ⋂ (m : ℕ+),
          ((psi (y : X) (m : ℕ)).ker : Set (FreeGroup X)) := by
      ext w; simp [H]
    rw [this]
    refine isClosed_iInter fun y => isClosed_iInter fun m => ?_
    have : NeZero (m : ℕ) := ⟨m.ne_zero⟩
    exact closed_ker _
  · have hle : H.map α.toMonoidHom ≤ H := by
      rintro _ ⟨w, hw, rfl⟩
      rw [SetLike.mem_coe, memH] at hw
      rw [memH]
      intro y hy m
      have := congrArg (fun f => f w) (hcomp y (m : ℕ))
      simp only [MonoidHom.coe_comp, Function.comp_apply] at this
      rw [this]
      apply hw
      simp [σ, e] at hy ⊢
      omega
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 : FreeGroup.of (e.symm 0) ∈ H := by
      rw [memH]
      intro y hy m
      have hne : e.symm 0 ≠ y := by
        intro h; subst h; simp at hy
      simp [psi, hne]
    rw [← heq, Subgroup.mem_map_equiv, memH] at h0
    have hs : α.symm (FreeGroup.of (e.symm 0)) = FreeGroup.of (e.symm (-1)) := by
      show FreeGroup.map σ.symm (FreeGroup.of (e.symm 0)) = _
      rw [FreeGroup.map.of]
      congr 1
      simp [σ]
    have := h0 (e.symm (-1)) (by simp) 2
    rw [hs, psi, FreeGroup.lift_apply_of, if_pos rfl] at this
    exact absurd this (by decide)
