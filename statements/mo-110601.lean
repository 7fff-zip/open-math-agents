import Mathlib

/-!
# Completeness for spaces of eventually bounded nets

Source: https://mathoverflow.net/questions/110601
Credit: @xor2k

The question (MathOverflow 110601) reads:
  Let A be a directed set, and l^infty_A the (complex vector) space of all eventually bounded
  nets A -> C. We can define the limit superior seminorm on l^infty_A:
    ||(u_alpha)|| := inf_{alpha in A} sup_{beta >= alpha} |u_beta| .
  [...]
  Now my questions are :
  1) Is l^infty_A a complete seminormed space ?
  2) Is the subspace c_A of convergent nets A -> C a closed subset of l^infty_A ?.
  3) Is there a reference for these type of questions ? Is the space l^infty_A (for general
  directed set A) used or studied somewhere in the litterature?

What is stated: the answer YES to 1) (first conjunct of `main`) and YES to 2) (second
conjunct), for every directed set `A`. Question 3) asks for references and is not stated.

Conventions and reading choices:
* A directed set is a nonempty type with a preorder in which any two elements have an upper
  bound (`Preorder`, `IsDirected A (· ≤ ·)`, `Nonempty A`); antisymmetry is not required.
  Nets are functions `A → ℂ`; convergence of a net is `Tendsto u atTop (𝓝 L)`.
* `EvBounded u`: there are `α` and `M` with `‖u β‖ ≤ M` for all `β ≥ α`; these nets form
  l^infty_A.
* `lsn u = ⨅ α, ⨆ β ≥ α, ‖u β‖` is the limit superior seminorm, computed in `[0, ∞]`
  (`ENNReal`) so that the suprema are always defined; on l^infty_A it is finite and its real
  value is exactly the seminorm of the question.
* 1) Complete seminormed space: every sequence `u k` in l^infty_A that is Cauchy for the
  seminorm (`lsn (u k - u l) < ε` for all `k, l ≥ N`) converges in the seminorm to some
  `v` in l^infty_A (`lsn (u k - v) → 0`; limits are not unique for a seminorm).
* 2) Closed subset: since a seminormed space is first countable, closedness of c_A in
  l^infty_A is stated sequentially: if convergent nets `u k` converge in the seminorm to
  some `v` in l^infty_A, then `v` is a convergent net.
-/

namespace OMA.S_mo_110601

open Filter Topology

/-- The limit superior seminorm `‖u‖ = inf_α sup_{β ≥ α} |u_β|`, valued in `[0, ∞]`. -/
noncomputable def lsn {A : Type} [Preorder A] (u : A → ℂ) : ENNReal :=
  ⨅ α : A, ⨆ β : A, ⨆ (_ : α ≤ β), ENNReal.ofReal ‖u β‖

/-- `u` is eventually bounded. -/
def EvBounded {A : Type} [Preorder A] (u : A → ℂ) : Prop :=
  ∃ α : A, ∃ M : ℝ, ∀ β, α ≤ β → ‖u β‖ ≤ M

/-- 1) l^infty_A is complete for the limit superior seminorm, and 2) the convergent nets form
a closed subset of it. -/
theorem main :
    (∀ (A : Type) [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (u : ℕ → A → ℂ),
      (∀ k, EvBounded (u k)) →
      (∀ ε : ENNReal, 0 < ε → ∃ N, ∀ k ≥ N, ∀ l ≥ N, lsn (u k - u l) < ε) →
      ∃ v : A → ℂ, EvBounded v ∧ Tendsto (fun k => lsn (u k - v)) atTop (𝓝 0)) ∧
    (∀ (A : Type) [Preorder A] [IsDirected A (· ≤ ·)] [Nonempty A] (u : ℕ → A → ℂ)
      (v : A → ℂ),
      (∀ k, EvBounded (u k) ∧ ∃ L : ℂ, Tendsto (u k) atTop (𝓝 L)) →
      EvBounded v → Tendsto (fun k => lsn (u k - v)) atTop (𝓝 0) →
      ∃ L : ℂ, Tendsto v atTop (𝓝 L)) := by
  sorry

end OMA.S_mo_110601
