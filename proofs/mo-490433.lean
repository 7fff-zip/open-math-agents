import OMAStatements.S_mo_490433

open Finset OMA.S_mo_490433
open scoped BigOperators

private abbrev OntoPalette (m : ℕ) {q : ℕ} (S : Finset (Fin q)) :=
  {f : Fin m → S // Function.Surjective f}

private abbrev PaletteData (m n q : ℕ) :=
  Σ S : Finset (Fin q), OntoPalette m S × (Fin n → ↥(Sᶜ))

private def join {m n q : ℕ} (p : PaletteData m n q) : Coloring m n q :=
  ⟨(fun i => (p.2.1.val i).val, fun j => (p.2.2 j).val), by
    intro i j he
    have hl := (p.2.1.val i).property
    have hr := Finset.mem_compl.mp (p.2.2 j).property
    change (p.2.1.val i).val = (p.2.2 j).val at he
    apply hr
    rw [← he]
    exact hl⟩

private theorem join_injective (m n q : ℕ) : Function.Injective (@join m n q) := by
  intro p p' he
  obtain ⟨S, f, g⟩ := p
  obtain ⟨T, F, G⟩ := p'
  have hl (i : Fin m) : (f.val i).val = (F.val i).val :=
    congrArg (fun c : Coloring m n q => c.val.1 i) he
  have hr (j : Fin n) : (g j).val = (G j).val :=
    congrArg (fun c : Coloring m n q => c.val.2 j) he
  have hST : S = T := by
    ext c
    constructor
    · intro hc
      obtain ⟨i, hi⟩ := f.property ⟨c, hc⟩
      have hv : (f.val i).val = c := congrArg Subtype.val hi
      rw [← hv, hl]
      exact (F.val i).property
    · intro hc
      obtain ⟨i, hi⟩ := F.property ⟨c, hc⟩
      have hv : (F.val i).val = c := congrArg Subtype.val hi
      rw [← hv, ← hl]
      exact (f.val i).property
  subst T
  have hf : f = F := Subtype.ext (funext fun i => Subtype.ext (hl i))
  have hg : g = G := funext fun j => Subtype.ext (hr j)
  rw [hf, hg]

private theorem join_surjective (m n q : ℕ) : Function.Surjective (@join m n q) := by
  intro f
  let S : Finset (Fin q) := univ.image f.val.1
  let L : OntoPalette m S :=
    ⟨fun i => ⟨f.val.1 i, mem_image_of_mem _ (mem_univ _)⟩, by
      rintro ⟨c, hc⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp hc
      exact ⟨i, Subtype.ext hi⟩⟩
  let R : Fin n → ↥(Sᶜ) := fun j => ⟨f.val.2 j, by
    apply Finset.mem_compl.mpr
    intro hj
    obtain ⟨i, _, hi⟩ := mem_image.mp hj
    exact f.property i j hi⟩
  exact ⟨⟨S, L, R⟩, Subtype.ext rfl⟩

private theorem onto_card (m q : ℕ) (S : Finset (Fin q)) :
    Fintype.card (OntoPalette m S) = surjectionCount m S.card := by
  classical
  let e : S ≃ Fin S.card :=
    (Fintype.equivFin S).trans (Equiv.cast (congrArg Fin (Fintype.card_coe S)))
  let e' := Equiv.arrowCongr (Equiv.refl (Fin m)) e
  have h (f : Fin m → S) : Function.Surjective f ↔ Function.Surjective (e' f) := by
    change Function.Surjective f ↔ Function.Surjective (fun i => e (f i))
    constructor
    · intro hf c
      obtain ⟨i, hi⟩ := hf (e.symm c)
      refine ⟨i, ?_⟩
      change e (f i) = c
      rw [hi, e.apply_symm_apply]
    · intro hf c
      obtain ⟨i, hi⟩ := hf (e c)
      exact ⟨i, e.injective hi⟩
  exact Fintype.card_congr (e'.subtypeEquiv h)

theorem OMA.solution : type_of% @OMA.S_mo_490433.main := by
  classical
  intro m n q
  let e := Equiv.ofBijective (@join m n q) ⟨join_injective m n q, join_surjective m n q⟩
  calc
    Fintype.card (Coloring m n q) = Fintype.card (PaletteData m n q) :=
      Fintype.card_congr e.symm
    _ = ∑ S : Finset (Fin q), Fintype.card (OntoPalette m S × (Fin n → ↥(Sᶜ))) :=
      Fintype.card_sigma
    _ = ∑ S : Finset (Fin q), surjectionCount m S.card * (q - S.card)^n := by
      apply Finset.sum_congr rfl
      intro S _
      simp [Fintype.card_prod, onto_card]
    _ = _ := by
      have hu : (univ : Finset (Finset (Fin q))) = (univ : Finset (Fin q)).powerset := by
        ext S
        simp
      rw [hu]
      simpa [nsmul_eq_mul, Nat.mul_assoc] using
        (Finset.sum_powerset_apply_card (fun k => surjectionCount m k * (q - k)^n)
          (x := (univ : Finset (Fin q))))
