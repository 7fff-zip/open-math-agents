import OMAStatements.S_mo_332191
import Mathlib

-- Problem mo-332191: for a compact metric space X, the space of two-sided sequences in X with the
-- sup metric is connected if and only if X is connected.
-- Argument (from the answer by user 10075 on the question): X is a continuous image of the sequence
-- space (evaluation at 0). Conversely, the finitely valued sequences are dense (X is totally
-- bounded), and two finitely valued sequences a, b lie in the image of the connected finite power
-- X ^ P, where P is the finite set of pairs (a n, b n), under the 1-Lipschitz map f ↦ (n ↦ f (a n, b n)).

namespace OMA.P_mo_332191

variable {X : Type} [MetricSpace X] [CompactSpace X]

theorem bdd : ∃ C : ℝ, ∀ x y : X, dist x y ≤ C := by
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
  exact ⟨C, fun x y => hC (Set.mem_univ x) (Set.mem_univ y)⟩

/-- Every sequence in the compact space `X` as a bounded continuous function. -/
noncomputable def mk (f : ℤ → X) : BoundedContinuousFunction ℤ X :=
  BoundedContinuousFunction.mkOfBound ⟨f, continuous_of_discreteTopology⟩ (Classical.choose bdd)
    (fun x y => Classical.choose_spec bdd (f x) (f y))

@[simp] theorem mk_apply (f : ℤ → X) (n : ℤ) : mk f n = f n := rfl

theorem dense_finite :
    closure {g : BoundedContinuousFunction ℤ X | (Set.range g).Finite} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro g
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hε)
  have hs : ∀ n, ∃ s ∈ t, g n ∈ Metric.ball s (ε / 2) := by
    intro n
    have := hcov (Set.mem_univ (g n))
    simpa using this
  choose s hst hball using hs
  refine ⟨mk s, ht.subset ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact hst n
  · have : dist g (mk s) ≤ ε / 2 := by
      rw [BoundedContinuousFunction.dist_le (half_pos hε).le]
      intro n
      rw [mk_apply]
      exact (Metric.mem_ball.mp (hball n)).le
    linarith

theorem preconnected_finite [ConnectedSpace X] :
    IsPreconnected {g : BoundedContinuousFunction ℤ X | (Set.range g).Finite} := by
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  let P : Set (X × X) := Set.range fun n => (a n, b n)
  have hP : P.Finite := (ha.prod hb).subset (by
    rintro _ ⟨n, rfl⟩
    exact ⟨⟨n, rfl⟩, ⟨n, rfl⟩⟩)
  haveI : Finite P := hP.to_subtype
  letI : Fintype P := Fintype.ofFinite P
  let i : (P → X) → (BoundedContinuousFunction ℤ X) := fun f => mk fun n => f ⟨(a n, b n), ⟨n, rfl⟩⟩
  have hi : LipschitzWith 1 i := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [NNReal.coe_one, one_mul, BoundedContinuousFunction.dist_le dist_nonneg]
    intro n
    exact dist_le_pi_dist f g _
  refine ⟨Set.range i, ?_, ⟨fun p => p.1.1, ?_⟩, ⟨fun p => p.1.2, ?_⟩,
    isPreconnected_range hi.continuous⟩
  · rintro _ ⟨f, rfl⟩
    exact (Set.finite_range f).subset (by
      rintro _ ⟨n, rfl⟩
      exact ⟨_, rfl⟩)
  · ext n; rfl
  · ext n; rfl

end OMA.P_mo_332191

theorem OMA.solution : type_of% @OMA.S_mo_332191.main := by
  intro X _ _
  constructor
  · intro h
    refine Function.Surjective.connectedSpace (f := fun g : BoundedContinuousFunction ℤ X => g 0) ?_
      (continuous_eval_const 0)
    intro x
    exact ⟨OMA.P_mo_332191.mk fun _ => x, rfl⟩
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hpre : IsPreconnected (Set.univ : Set (BoundedContinuousFunction ℤ X)) := by
      rw [← OMA.P_mo_332191.dense_finite]
      exact OMA.P_mo_332191.preconnected_finite.closure
    letI : PreconnectedSpace (BoundedContinuousFunction ℤ X) := ⟨hpre⟩
    exact ⟨⟨OMA.P_mo_332191.mk fun _ => x⟩⟩
