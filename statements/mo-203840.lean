import Mathlib

/-!
# Two questions on hyperspace of a metric space

Source: https://mathoverflow.net/questions/203840
Credit: @xor2k

The question (MathOverflow 203840) reads:
  Let $(X,T)$ be a compact metrizable space. For every metric $d$ on $X$ which is $T-$ compatible,
  the Hausdorff metric on $2^{X}$ gives a topology on $2^{X}$.
  (Up to homeomorphism) is this topology independent of the metric $d$?
  [...]
  We add the empty set to the hyper space as an isolated point, in order to avoid the obvious
  false for finite $X$ and $Y$.

What is stated: the answer YES to the first question. The second question of the post (under
what natural topology on the continuous maps from Y to 2^X one has a homeomorphism with
2^(X x Y)) asks for a topology to be found and is not stated.

Reading choices:
* A compact metrizable space with two compatible metrics is modelled as a type `X` with two
  metric space structures `d₁`, `d₂` inducing the same topology, compact for it.
* The hyperspace `2^X` is the type `TopologicalSpace.Closeds X` of all closed subsets of `X`
  (for the common topology), with the topology of the extended Hausdorff distance
  `EMetric.hausdorffEDist` of the metric (Mathlib instance `Closeds.instEMetricSpace`). The
  empty set has distance infinity to every nonempty closed set, so it is an isolated point, as
  the post prescribes; on the nonempty closed sets this is the Hausdorff metric.
* Independent up to homeomorphism: the two hyperspace topologies are homeomorphic.
-/

namespace OMA.S_mo_203840

/-- The hyperspace of closed subsets of `X`, for the topology of the metric `d`. -/
abbrev Hyp (X : Type) (d : MetricSpace X) : Type :=
  @TopologicalSpace.Closeds X d.toUniformSpace.toTopologicalSpace

/-- The topology on the hyperspace given by the (extended) Hausdorff distance of `d`. -/
noncomputable abbrev hausdorffTop (X : Type) (d : MetricSpace X) : TopologicalSpace (Hyp X d) :=
  @UniformSpace.toTopologicalSpace _ (@PseudoEMetricSpace.toUniformSpace _
    (@EMetricSpace.toPseudoEMetricSpace _
      (@TopologicalSpace.Closeds.instEMetricSpace X d.toEMetricSpace)))

/-- For two compatible metrics on a compact metrizable space, the Hausdorff metric topologies on
the hyperspace of closed sets are homeomorphic. -/
theorem main : ∀ (X : Type) (d₁ d₂ : MetricSpace X),
    d₁.toUniformSpace.toTopologicalSpace = d₂.toUniformSpace.toTopologicalSpace →
    @CompactSpace X d₁.toUniformSpace.toTopologicalSpace →
    Nonempty (@Homeomorph (Hyp X d₁) (Hyp X d₂) (hausdorffTop X d₁) (hausdorffTop X d₂)) := by
  sorry

end OMA.S_mo_203840
