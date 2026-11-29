import OMAStatements.S_mo_140045

open OMA.S_mo_140045

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_140045.main) := by
  rintro ⟨p, hp⟩
  let α := Ty.atom 0
  let Γ := [Ty.arr α α]
  let goals : List Goal := [(Γ, α)]
  have hloop : Step goals goals := Or.inl ⟨[α], by simp [Γ], rfl⟩
  have h := hp Γ α (fun _ => goals) (p.eval α.size + 1) rfl (fun _ _ => hloop)
  omega
