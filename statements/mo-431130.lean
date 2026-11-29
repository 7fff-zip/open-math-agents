import Mathlib

/-!
# Can the Banach-Tarski paradox or Tarski's circle-squaring problem be done with hinges?

Source: https://mathoverflow.net/questions/431130 (Sam Forster). The question asks whether the
continuous motions realising the Banach-Tarski paradox and Tarski's circle-squaring problem can
be taken to be hinged dissections, in the sense of the formal definition given in the question.
The body asks this about both results, so the statement is the conjunction of the two
existence claims.

`HingedDissection A B` transcribes the source's definition literally:
1. a finite partition `P 0, ..., P (n-1)` of `A` into nonempty pieces;
2. time-dependent isometries `σ i t`, continuous in `t` (here: jointly continuous in `(t, x)`
   on `[0,1] × E`, which for families of isometries is equivalent to continuity in `t` for
   every point);
3. hinges `(h k, {P (a k), P (b k)})` with `h k` in the closure of both pieces;
satisfying: every `σ i 0` is the identity; for each `t ∈ [0,1]` the moved pieces are pairwise
disjoint; the moved pieces at `t = 1` have union `B`; each hinge point is moved identically by
the isometries of its two pieces; and any two pieces are joined by a chain of hinges, i.e. the
graph on pieces whose edges are the hinges is connected. Hinges are points, as the source
requires in dimension three.

Configurations, following the source:
* Banach-Tarski: the closed unit ball of `ℝ³` is dissected into two closed unit balls whose
  boundaries meet in exactly one point (centres `± e₀`, touching at the origin).
* Circle squaring: the closed unit disc of `ℝ²` is dissected into a closed square of the same
  area `π`, namely `[0, √π]²` (Laczkovich's theorem holds for a disc and a square of equal
  area).

Credit: @Evyrrun
-/

namespace OMA.S_mo_431130

open Set

/-- A hinged dissection of `A` into `B`, as defined in the source. -/
def HingedDissection {E : Type*} [MetricSpace E] (A B : Set E) : Prop :=
  ∃ (n m : ℕ) (P : Fin n → Set E) (σ : Fin n → ℝ → E → E) (h : Fin m → E)
    (a b : Fin m → Fin n),
    (∀ i, (P i).Nonempty) ∧ Pairwise (fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = A ∧
    (∀ i t, Isometry (σ i t)) ∧
    (∀ i, ContinuousOn (fun p : ℝ × E => σ i p.1 p.2) (Icc 0 1 ×ˢ univ)) ∧
    (∀ k, h k ∈ closure (P (a k)) ∩ closure (P (b k))) ∧
    (∀ i, σ i 0 = id) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Pairwise (fun i j => Disjoint (σ i t '' P i) (σ j t '' P j))) ∧
    (⋃ i, σ i 1 '' P i) = B ∧
    (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, σ (a k) t (h k) = σ (b k) t (h k)) ∧
    (SimpleGraph.fromRel (fun i j => ∃ k, a k = i ∧ b k = j)).Connected

/-- The unit vector `e₀` of `ℝ³`. -/
noncomputable def e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

theorem main :
    HingedDissection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
        (Metric.closedBall (-e₀) 1 ∪ Metric.closedBall e₀ 1) ∧
      HingedDissection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
        {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc 0 (Real.sqrt Real.pi)} := by
  sorry

end OMA.S_mo_431130
