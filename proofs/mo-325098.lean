import OMAStatements.S_mo_325098
import Mathlib.Topology.Separation.Basic

theorem OMA.solution : type_of% @OMA.S_mo_325098.main := by
  refine ⟨fun x _ => x 0, continuous_pi fun _ => continuous_apply 0, ?_, ?_⟩
  · have hfin : (Set.range fun (x : ℕ → Bool) (_ : ℕ) => x 0).Finite := by
      refine (Set.finite_range fun (b : Bool) (_ : ℕ) => b).subset ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨x 0, rfl⟩
    have : Finite (Set.range fun (x : ℕ → Bool) (_ : ℕ) => x 0) := hfin.to_subtype
    intro U _
    exact isOpen_discrete _
  · intro h
    apply Set.infinite_univ (α := ℕ)
    refine (h 0).subset ?_
    intro i _
    refine ⟨fun _ => false, fun k => decide (k = 0), ?_, ?_⟩
    · intro k hk
      simp [hk]
    · simp
