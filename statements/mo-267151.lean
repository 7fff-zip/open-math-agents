import Mathlib

/-!
# Generalize upper semicontinuous regularization using Borel Hierachy

Source: https://mathoverflow.net/questions/267151/generalize-upper-semicontinuous-regularization-using-borel-hierachy
Credit: @xor2k

The question (MathOverflow 267151) reads:
  Let $X$ be a metric space. Suppose a real-valued function $f:X\rightarrow \mathbb{R}$ is upper
  semicontinuous class $2$ if for all $c \in \mathbb{R},$ its preimage $f^{-1}(-\infty,c)$ is
  $F_{\sigma}$.
  [...]
  Denote the class of upper semicontinuous class 2 as $SB(2).$
  Question: For any bounded function $f$ on $X$, define regularization of $f$ as
  $\hat{f}=\inf\{ g: g \in SB(2),g \geq f \}$. Is $\hat{f} \in SB(2)?$

What is stated: the second question of the post (the one after UPDATE), read as the claim that
for every metric space X and every bounded real function f on X, the regularization of f is
upper semicontinuous class 2. The first question of the post (a decreasing sequence in SB(2)
with infimum f) is not stated: the post itself answers it in its UPDATE (take f + 1/n).

Conventions:
* A set is F_sigma if it is the union of a sequence of closed sets (`IsFSigma`).
* `SB2 g`: for every real c the preimage of the open ray (-infinity, c) under g is F_sigma.
* `reg f x` is the infimum, over all g in SB(2) with g >= f pointwise, of the values g x, that
  is, the infimum of the family of functions is taken pointwise (`sInf` of a set of reals; the
  set is nonempty for bounded f, since a large constant belongs to SB(2), and bounded below by
  f x).
* Bounded: there is M with |f x| <= M for all x.
* X ranges over all metric spaces `X : Type`.
-/

namespace OMA.S_mo_267151

/-- A set is `F_σ`: a countable union of closed sets. -/
def IsFSigma {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

/-- Upper semicontinuous class 2: every preimage `g⁻¹(-∞, c)` is `F_σ`. -/
def SB2 {X : Type*} [TopologicalSpace X] (g : X → ℝ) : Prop :=
  ∀ c : ℝ, IsFSigma (g ⁻¹' Set.Iio c)

/-- The regularization `f̂ = inf { g : g ∈ SB(2), g ≥ f }`, taken pointwise. -/
noncomputable def reg {X : Type*} [TopologicalSpace X] (f : X → ℝ) : X → ℝ :=
  fun x => sInf {y : ℝ | ∃ g : X → ℝ, SB2 g ∧ (∀ z, f z ≤ g z) ∧ y = g x}

/-- For every bounded function `f` on a metric space, `f̂ ∈ SB(2)`. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] (f : X → ℝ), (∃ M : ℝ, ∀ x, |f x| ≤ M) → SB2 (reg f) := by
  sorry

end OMA.S_mo_267151
