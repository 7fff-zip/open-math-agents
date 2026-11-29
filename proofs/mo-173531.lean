import OMAStatements.S_mo_173531
import Mathlib

open OMA.S_mo_173531

theorem OMA.solution : type_of% @OMA.S_mo_173531.main := by
  intro M _ _ K ε hK hε
  classical
  constructor
  · rintro ⟨φ,⟨z,hz⟩,lip,square⟩
    let f (x : M) := (x,φ x)
    have inj : Function.Injective f := fun _ _ h => congrArg Prod.fst h
    have hi : Function.Injective φ := by
      intro x y h
      by_contra hn
      have hp := mul_pos (inv_pos.mpr (show 0 < K by linarith)) (dist_pos.mpr hn)
      have hl := (lip x y).1
      rw [h, dist_self] at hl
      linarith
    have edge (x y : M) (hxy : x ≠ y) : ok K ε (f x) (f y) := by
      refine ⟨hxy,hi.ne hxy,(lip x y).1,(lip x y).2,?_⟩
      intro hv
      change φ x = y at hv
      subst y
      exact square x
    refine ⟨Finset.univ.image f, by simp [Finset.card_image_of_injective _ inj], ?_, ?_⟩
    · intro u hu v hv hne
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hv
      have hxy : x ≠ y := fun he => hne (congrArg f he)
      exact ⟨edge x y hxy,edge y x hxy.symm⟩
    · exact ⟨f z,Finset.mem_image_of_mem _ (Finset.mem_univ _),hz.symm⟩
  · rintro ⟨C,hcard,hcl,⟨z,hz,hdiag⟩⟩
    let π (v : C) := v.val.1
    have hi : Function.Injective π := by
      intro a b he
      by_contra hne
      exact (hcl a.property b.property (fun hh => hne (Subtype.ext hh))).1.1 he
    have bij := (Fintype.bijective_iff_injective_and_card π).mpr ⟨hi,by simpa using hcard⟩
    let e := Equiv.ofBijective π bij
    let φ (x : M) := (e.symm x).val.2
    have mem (x : M) : (x,φ x) ∈ C := by
      have he : (e.symm x).val.1 = x := e.apply_symm_apply x
      have h := (e.symm x).property
      convert h using 1
      exact Prod.ext he.symm rfl
    have edge (x y : M) (hxy : x ≠ y) : ok K ε (x,φ x) (y,φ y) :=
      (hcl (mem x) (mem y) (fun hh => hxy (congrArg Prod.fst hh))).1
    refine ⟨φ, ?_, ?_, ?_⟩
    · refine ⟨z.1,?_⟩
      have eq : e.symm z.1 = ⟨z,hz⟩ := e.injective (e.apply_symm_apply _)
      simpa [φ,eq] using hdiag.symm
    · intro x y
      by_cases h : x = y
      · subst y; simp
      · exact ⟨(edge x y h).2.2.1,(edge x y h).2.2.2.1⟩
    · intro x
      by_cases h : x = φ x
      · simpa [← h] using hε.le
      · exact (edge x (φ x) h).2.2.2.2 rfl
