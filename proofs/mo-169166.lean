import OMAStatements.S_mo_169166

open Function Filter LinearMap OMA.S_mo_169166

private lemma nilpotent_of_noninjective {A X : Type*} [Ring A] [AddCommGroup X]
    [Module A X] [IsArtinian A X] [IsNoetherian A X] (hX : Indecomposable A X)
    (a : Module.End A X) (ha : ¬ Injective a) : IsNilpotent a := by
  obtain ⟨x, hx, hax⟩ : ∃ x : X, x ≠ 0 ∧ a x = 0 := by
    by_contra! hh
    apply ha
    intro x y h
    apply sub_eq_zero.mp
    by_contra hne
    exact hh (x - y) hne (by rw [map_sub, h, sub_self])
  obtain ⟨n, hn⟩ := eventually_atTop.mp a.eventually_isCompl_ker_pow_range_pow
  have hxmem : x ∈ ker (a ^ (n + 1)) := by
    rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply, hax, map_zero]
  rcases hX _ _ (hn (n + 1) (Nat.le_succ n)) with hk | hr
  · rw [hk, Submodule.mem_bot] at hxmem
    exact (hx hxmem).elim
  · exact ⟨n + 1, range_eq_bot.mp hr⟩

private lemma retract_of_section {A X P Y : Type*} [Ring A]
    [AddCommGroup X] [Module A X] [AddCommGroup P] [Module A P]
    [AddCommGroup Y] [Module A Y]
    {i : X →ₗ[A] P} {q : P →ₗ[A] Y} (hi : Injective i) (he : Exact i q)
    (s : Y →ₗ[A] P) (hs : ∀ y, q (s y) = y) :
    ∃ r : P →ₗ[A] X, ∀ x, r (i x) = x := by
  let d : P →ₗ[A] P := LinearMap.id - s.comp q
  have hd (z : P) : d z ∈ range i := by
    rw [← LinearMap.exact_iff.mp he, LinearMap.mem_ker]
    change q (z - s (q z)) = 0
    rw [map_sub, hs, sub_self]
  let e := LinearEquiv.ofInjective i hi
  refine ⟨e.symm.toLinearMap.comp (d.codRestrict (range i) hd), fun x => ?_⟩
  change e.symm ⟨d (i x), hd (i x)⟩ = x
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  have hqi : q (i x) = 0 := (he (i x)).2 ⟨x, rfl⟩
  change i x - s (q (i x)) = i x
  rw [hqi, map_zero, sub_zero]

set_option maxHeartbeats 600000 in
theorem OMA.solution : type_of% @OMA.S_mo_169166.main := by
  intro K A X Y Z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hX hY f u v hf hfi hfs
  dsimp only
  let i := f.rangeRestrict.prod u
  let q := f.range.subtype.coprod v
  change Injective i → Exact i q → Surjective q → ¬ ∃ s, q.comp s = LinearMap.id
  intro hi he _ ⟨s, hs⟩
  have hs' (y : Y) : q (s y) = y := DFunLike.congr_fun hs y
  obtain ⟨r, hr⟩ := retract_of_section hi he s hs'
  let r₁ := r.comp (inl A f.range Z)
  let r₂ := r.comp (inr A f.range Z)
  let a : Module.End A X := r₁.comp f.rangeRestrict
  let b : Module.End A X := r₂.comp u
  have hab : a + b = 1 := by
    ext x
    change r (f.rangeRestrict x, 0) + r (0, u x) = x
    rw [← map_add]
    simpa [i] using hr x
  have ha : ¬ Injective a := by
    intro ha
    apply hfi
    intro x y hxy
    apply ha
    change r₁ (f.rangeRestrict x) = r₁ (f.rangeRestrict y)
    exact congrArg r₁ (Subtype.ext hxy)
  let : IsArtinian A X := isArtinian_of_tower K (inferInstance : IsArtinian K X)
  let : IsNoetherian A X := isNoetherian_of_tower K (inferInstance : IsNoetherian K X)
  have hb : b = 1 - a := by
    rw [← hab, add_comm a b, add_sub_cancel_right]
  have hb' : Bijective b := (Module.End.isUnit_iff b).mp
    (hb ▸ (nilpotent_of_noninjective hX a ha).isUnit_one_sub)
  let e := LinearEquiv.ofBijective b hb'
  let t : Z →ₗ[A] X := e.symm.toLinearMap.comp r₂
  have ht (x : X) : t (u x) = x := e.symm_apply_apply x
  let p : f.range × Z →ₗ[A] f.range := fst A f.range Z -
    f.rangeRestrict.comp (t.comp (snd A f.range Z))
  have hp (x : X) : p (i x) = 0 := by
    change f.rangeRestrict x - f.rangeRestrict (t (u x)) = 0
    rw [ht, sub_self]
  have hpq (z : f.range × Z) : p (s (q z)) = p z := by
    have hz : q (s (q z) - z) = 0 := by rw [map_sub, hs', sub_self]
    obtain ⟨x, hx⟩ := (he _).1 hz
    have hx' := hp x
    rw [hx, map_sub, sub_eq_zero] at hx'
    exact hx'
  have hproj (y : f.range) : p (s y) = y := by
    have hy := hpq (y, 0)
    have hyq : q (y, 0) = (y : Y) := by simp [q]
    have hyp : p (y, 0) = y := by
      change y - f.rangeRestrict (t 0) = y
      rw [map_zero, map_zero, sub_zero]
    rwa [hyq, hyp] at hy
  have hcomp := LinearMap.isCompl_of_proj (f := p.comp s) hproj
  rcases hY _ _ hcomp with hzero | hker
  · exact hf (range_eq_bot.mp hzero)
  · have htop : f.range = ⊤ := by simpa [hker] using hcomp.sup_eq_top
    exact hfs (range_eq_top.mp htop)
