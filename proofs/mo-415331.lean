import OMAStatements.S_mo_415331

open scoped BigOperators

private lemma finite_quotient {k A M X J : Type} [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower k A X] [Module.Finite k X]
    [Fintype J] (f : M →ₗ[A] X) (φ : J → M →ₗ[k] k) :
    ∃ K : Submodule A M, K ≤ f.ker ∧ Module.Finite k (M ⧸ K) ∧
      ∀ j x, x ∈ K → φ j x = 0 := by
  classical
  let K : Submodule A M :=
    { carrier := {x | f x = 0 ∧ ∀ a : A, ∀ j, φ j (a • x) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change f x = 0 ∧ (∀ a : A, ∀ j, φ j (a • x) = 0) at hx
        change f y = 0 ∧ (∀ a : A, ∀ j, φ j (a • y) = 0) at hy
        exact ⟨by simp [hx.1, hy.1], fun a j => by simp [smul_add, hx.2 a j, hy.2 a j]⟩
      smul_mem' := by
        intro a x hx
        change f x = 0 ∧ (∀ a : A, ∀ j, φ j (a • x) = 0) at hx
        exact ⟨by simp [hx.1], fun b j => by simpa [mul_smul] using hx.2 (b*a) j⟩ }
  refine ⟨K, fun x hx => hx.1, ?_, fun j x hx => ?_⟩
  · let ab := Module.finBasis k A
    let E : M →ₗ[k] X × ((Fin (Module.finrank k A) × J) → k) :=
      (f.restrictScalars k).prod (LinearMap.pi fun ij =>
        (φ ij.2).comp (DistribSMul.toLinearMap k M (ab ij.1)))
    have hker : K.restrictScalars k = E.ker := by
      ext x
      change (f x = 0 ∧ (∀ a : A, ∀ j, φ j (a • x) = 0)) ↔ E x = 0
      constructor
      · intro hx
        exact Prod.ext hx.1 (funext fun ij => hx.2 (ab ij.1) ij.2)
      · intro he
        refine ⟨congrArg Prod.fst he, fun a j => ?_⟩
        let t : A →ₗ[k] k := (φ j).comp
          ((LinearMap.applyₗ x).comp (Algebra.lsmul k k M).toLinearMap)
        have ht : t = 0 := ab.ext fun i => congrFun (congrArg Prod.snd he) (i,j)
        exact congrFun (congrArg DFunLike.coe ht) a
    change Module.Finite k (M ⧸ K.restrictScalars k)
    rw [hker]
    exact Submodule.CoFG.ker E
  · have hx' : f x = 0 ∧ (∀ a : A, ∀ j, φ j (a • x) = 0) := hx
    simpa using hx'.2 1 j

theorem OMA.solution : type_of% @OMA.S_mo_415331.main := by
  classical
  intro k A X M _ _ _ _ _ _ _ _ _ _ _ _ _ f hf hsplit
  let I := Fin (Module.finrank k X)
  let J := Fin (Module.finrank k A)
  let xb := Module.finBasis k X
  let ab := Module.finBasis k A
  let W := ((J × I) → M) × (I → X)
  let D : (X →ₗ[k] M) →ₗ[k] W :=
    (LinearMap.pi fun ji : J × I =>
      (DistribSMul.toLinearMap k M (ab ji.1)).comp (LinearMap.applyₗ (xb ji.2)) -
        LinearMap.applyₗ (ab ji.1 • xb ji.2)).prod
    (LinearMap.pi fun i : I => (f.restrictScalars k).comp (LinearMap.applyₗ (xb i)))
  let target : W := (0, xb)
  by_contra hn
  have htarget : target ∉ D.range := by
    rintro ⟨s, hs⟩
    have hδ (j : J) : (DistribSMul.toLinearMap k M (ab j)).comp s -
        s.comp (DistribSMul.toLinearMap k X (ab j)) = 0 :=
      xb.ext fun i => congrFun (congrArg Prod.fst hs) (j,i)
    have hsmul (a : A) (x : X) : s (a • x) = a • s x := by
      let L : A →ₗ[k] M :=
        (LinearMap.applyₗ (s x)).comp (Algebra.lsmul k k M).toLinearMap -
          s.comp ((LinearMap.applyₗ x).comp (Algebra.lsmul k k X).toLinearMap)
      have hL : L = 0 := ab.ext fun j => congrFun (congrArg DFunLike.coe (hδ j)) x
      exact (sub_eq_zero.mp (show a • s x - s (a • x) = 0 from
        congrFun (congrArg DFunLike.coe hL) a)).symm
    let sectionA : X →ₗ[A] M := ⟨⟨s, s.map_add⟩, hsmul⟩
    refine hn ⟨sectionA, ?_⟩
    have hlinear : (f.restrictScalars k).comp s = LinearMap.id :=
      xb.ext fun i => congrFun (congrArg Prod.snd hs) i
    exact LinearMap.ext fun x => congrFun (congrArg DFunLike.coe hlinear) x
  obtain ⟨ℓ, hℓ, hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem htarget inferInstance
  let φ : (J × I) → M →ₗ[k] k := fun ji =>
    ℓ.comp ((LinearMap.single k (fun _ : J × I => M) ji).prod (0 : M →ₗ[k] I → X))
  obtain ⟨K, hK, hfinite, hkill⟩ := finite_quotient f φ
  letI : Module.Finite k (M ⧸ K) := hfinite
  let G := K.liftQ f hK
  have hG : G.comp K.mkQ = f := Submodule.liftQ_mkQ _ _ _
  have hGsurj : Function.Surjective G := by
    intro x
    obtain ⟨m, rfl⟩ := hf x
    exact ⟨K.mkQ m, congrFun (congrArg DFunLike.coe hG) m⟩
  obtain ⟨sectionQ, hsectionQ⟩ :=
    hsplit (M ⧸ K) K.mkQ G K.mkQ_surjective hGsurj hG
  choose lift hlift using fun i : I => K.mkQ_surjective (sectionQ (xb i))
  let s : X →ₗ[k] M := xb.constr k lift
  have hLift : (K.mkQ.restrictScalars k).comp s = sectionQ.restrictScalars k := by
    apply xb.ext
    intro i
    change K.mkQ ((xb.constr k lift) (xb i)) = sectionQ (xb i)
    rw [xb.constr_basis]
    exact hlift i
  have hL (x : X) : K.mkQ (s x) = sectionQ x :=
    congrFun (congrArg DFunLike.coe hLift) x
  have hsecond : (D s).2 = target.2 := by
    funext i
    change f (s (xb i)) = xb i
    rw [← hG]
    change G (K.mkQ (s (xb i))) = xb i
    rw [hL]
    exact congrFun (congrArg DFunLike.coe hsectionQ) (xb i)
  have hdefect (ji : J × I) : (D s).1 ji ∈ K := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    change K.mkQ (ab ji.1 • s (xb ji.2) - s (ab ji.1 • xb ji.2)) = 0
    rw [map_sub, map_smul, hL, hL, map_smul, sub_self]
  have hsum : ((D s).1, (0 : I → X)) =
      ∑ ji : J × I, (Pi.single ji ((D s).1 ji), (0 : I → X)) := by
    ext u
    · simp [Prod.fst_sum, Finset.sum_apply, Finset.sum_pi_single]
    · simp [Prod.snd_sum]
  have hfirst : ℓ ((D s).1, 0) = 0 := by
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun ji _ => hkill ji _ (hdefect ji)
  have heq : D s = ((D s).1, (0 : I → X)) + target :=
    Prod.ext (by change (D s).1 = (D s).1 + 0; simp)
      (by change (D s).2 = 0 + target.2; simpa only [zero_add] using hsecond)
  have hz : ℓ (D s) = 0 := by
    have hm := Submodule.mem_map_of_mem (f := ℓ) (LinearMap.mem_range_self D s)
    rwa [hzero, Submodule.mem_bot] at hm
  rw [heq, map_add, hfirst, zero_add] at hz
  exact hℓ hz
