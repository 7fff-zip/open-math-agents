import Mathlib

/-!
# Extremal bases in finite-dimensional Banach spaces

Source: https://mathoverflow.net/questions/388960/extremal-bases-in-finite-dimensional-banach-spaces
Credit: @xor2k

The question (MathOverflow 388960) reads:
  Definition. A basis $e_1,\dots,e_n$ for a Banach space $X$ is called extremal if there exists a
  point $s$ in the unit sphere $S_X=\{x\in X:\|x\|=1\}$ such that for every $i\in\{1,\dots,n\}$
  the intersection $(s+\mathbb R\cdot e_i)\cap B_X$ of the line $s+\mathbb R\cdot e_i$ with the
  unit ball $B_X=\{x\in X:\|x\|\le 1\}$ is contained in the unit sphere $S_X$.
  [...]
  Problem. Has every finite-dimensional Banach space a non-extremal basis?
  Remark. The answer to this problem is affirmative for 2-dimensional Banach spaces.

What is stated: `main` is the assertion of the Problem, that every finite-dimensional Banach
space has a non-extremal basis. (The two examples and the remark of the post are not stated.)

Where it is settled: the only answer on the page (score 3) claims that the space ℓ∞ of
dimension n admits a non-extremal basis iff n ≤ 2, which would make `main` false; its argument
uses the 2^n vertices of the cube, each basis direction entering the open ball from at most two
of them.

Reading choices:
* Banach spaces are real (scalars `ℝ`), as in the line `s + ℝ e_i` of the definition. A
  finite-dimensional real normed space is automatically complete, so a finite-dimensional
  Banach space is a real normed space with `FiniteDimensional ℝ X`; it is taken in `Type`.
* A basis of `X` is a `Module.Basis` indexed by `Fin n` with `n = finrank ℝ X` (any basis of a
  finite-dimensional space can be indexed this way, so nothing is lost).
* The line `s + ℝ e_i` is the set of points `s + t • e_i`, `t : ℝ`; its intersection with the
  closed unit ball lies in the unit sphere iff `‖s + t • e_i‖ ≤ 1` implies `‖s + t • e_i‖ = 1`
  for every real `t`.
* The zero space is included; there the empty basis is non-extremal because the unit sphere
  is empty.
-/

namespace OMA.S_mo_388960

/-- A basis `e` is extremal if some point `s` of the unit sphere has the property that each line
`s + ℝ • e i` meets the closed unit ball only in points of the unit sphere. -/
def IsExtremal {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type}
    (e : Module.Basis ι ℝ X) : Prop :=
  ∃ s : X, ‖s‖ = 1 ∧ ∀ i : ι, ∀ t : ℝ, ‖s + t • e i‖ ≤ 1 → ‖s + t • e i‖ = 1

/-- Problem: every finite-dimensional real Banach space has a non-extremal basis. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      ∃ e : Module.Basis (Fin (Module.finrank ℝ X)) ℝ X, ¬ IsExtremal e := by
  sorry

end OMA.S_mo_388960
