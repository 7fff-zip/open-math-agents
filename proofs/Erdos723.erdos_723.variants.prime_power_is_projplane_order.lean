import FormalConjectures.ErdosProblems.«723»

/-! The strictly increasing point-count formula determines the order. -/

open Configuration
open scoped LinearAlgebra.Projectivization

theorem OMA.solution : type_of% @Erdos723.erdos_723.variants.prime_power_is_projplane_order := by
  classical
  intro n hn
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let P := ℙ K (Fin 3 → K)
  let : Fintype P := Fintype.ofFinite P
  refine ⟨P, P, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have points := Projectivization.card_of_finrank K (Fin 3 → K)
    (by simp : Module.finrank K (Fin 3 → K) = 3)
  change Nat.card P = _ at points
  rw [Nat.card_eq_fintype_card, ProjectivePlane.card_points P P, GaloisField.card p k hk.ne'] at points
  exact (strictMono_nat_of_lt_succ (f := fun q : ℕ => q ^ 2 + q + 1)
    (fun q => by nlinarith)).injective
    (by simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using points)
