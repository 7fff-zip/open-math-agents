import Mathlib

/-!
# Maximal ideals of the rings of Baire-One Functions

Source: https://mathoverflow.net/questions/104141
Credit: @joaonevess

The question, quoted: "A real function `f : X → ℝ` is called Baire-one function, if there is a
sequence `(f_n)` of continuous functions `f_n : X → ℝ` on `X` so that for all `x ∈ X`
`lim_{n → ∞} f_n(x) = f(x)`. [...] We denote the set of all Baire-one real functions on the space
`X` by `Ba₁(X)`. [...] `Ba₁(X)` forms a ring with pointwise addition and multiplication. For
simplicity let me consider `X = [0, 1]`. [...] the sets of the form
`M¹_x = {f ∈ Ba₁[0, 1] : f(x) = 0}` are maximal ideals of the ring `Ba₁[0, 1]`.
Question 1: Does there exist a maximal ideal in `Ba₁[0, 1]` other than maximal ideals of the form
`M¹_x` for `x ∈ X`? Question 2: Is the ring `Ba₁[0, 1]` a PM-ring? (i.e. a ring in which each
prime ideal is contained in a unique maximal ideal.)"

Both questions are stated, as the conjunction in `main`; both answers are "yes".
* Question 1 is settled by the answer collecting the comments (C. Conley): the functions with
  finite support form a proper ideal that is contained in no `M¹_x` (the indicator of `{x}` is
  Baire-one and lies in it), and a maximal ideal containing it is not of the form `M¹_x`.
* Question 2 is settled by a short argument (the comment proposed in that answer does not apply,
  since unbounded functions are allowed): for distinct maximal ideals `M`, `N` pick `m ∈ M`,
  `n ∈ N` with `m + n = 1`, and put `a = max (1/2 - m) 0`, `b = max (m - 1/2) 0`. Then `a * b = 0`
  while `a + m ≥ 1/2` and `b + n ≥ 1/2` are units of `Ba₁[0, 1]`, so `a ∉ M` and `b ∉ N`; hence no
  prime ideal lies in both `M` and `N`.

How the notions are read:
* `X = [0, 1]` is `Set.Icc (0 : ℝ) 1` with the subspace topology of `ℝ`.
* `IsBaireOne f`: there is a sequence `F n` of continuous functions `[0, 1] → ℝ` converging
  pointwise to `f`, exactly the definition quoted above.
* `Ba1` is the ring `Ba₁[0, 1]`: the Baire-one functions as a subring of all functions
  `[0, 1] → ℝ` with pointwise operations.
* `M1 x` is `M¹_x = {f ∈ Ba₁[0, 1] : f(x) = 0}`, the kernel of evaluation at `x`.
* "A maximal ideal other than the `M¹_x`" is an ideal `M` with `M.IsMaximal` and `M ≠ M1 x` for
  every `x ∈ [0, 1]`.
* `IsPMRing R`: every prime ideal of `R` is contained in exactly one maximal ideal.
-/

open Filter Topology

namespace OMA.S_mo_104141

/-- The space `X = [0, 1]`. -/
abbrev I01 : Type := Set.Icc (0 : ℝ) 1

/-- `f` is Baire-one: a pointwise limit of a sequence of continuous functions on `[0, 1]`. -/
def IsBaireOne (f : I01 → ℝ) : Prop :=
  ∃ F : ℕ → I01 → ℝ, (∀ n, Continuous (F n)) ∧
    ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))

/-- The ring `Ba₁[0, 1]` of Baire-one functions, with pointwise addition and multiplication. -/
def Ba1 : Subring (I01 → ℝ) where
  carrier := {f | IsBaireOne f}
  mul_mem' := by
    rintro f g ⟨F, hF, hFf⟩ ⟨G, hG, hGg⟩
    exact ⟨fun n x => F n x * G n x, fun n => (hF n).mul (hG n),
      fun x => (hFf x).mul (hGg x)⟩
  one_mem' := ⟨fun _ _ => 1, fun _ => continuous_const, fun _ => tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨F, hF, hFf⟩ ⟨G, hG, hGg⟩
    exact ⟨fun n x => F n x + G n x, fun n => (hF n).add (hG n),
      fun x => (hFf x).add (hGg x)⟩
  zero_mem' := ⟨fun _ _ => 0, fun _ => continuous_const, fun _ => tendsto_const_nhds⟩
  neg_mem' := by
    rintro f ⟨F, hF, hFf⟩
    exact ⟨fun n x => -F n x, fun n => (hF n).neg, fun x => (hFf x).neg⟩

/-- Evaluation at `x` as a ring homomorphism `Ba₁[0, 1] → ℝ`. -/
def evalAt (x : I01) : Ba1 →+* ℝ := (Pi.evalRingHom (fun _ : I01 => ℝ) x).comp Ba1.subtype

/-- `M¹_x = {f ∈ Ba₁[0, 1] : f(x) = 0}`. -/
def M1 (x : I01) : Ideal Ba1 := RingHom.ker (evalAt x)

/-- A PM-ring: each prime ideal is contained in a unique maximal ideal. -/
def IsPMRing (R : Type*) [CommRing R] : Prop :=
  ∀ P : Ideal R, P.IsPrime → ∃! M : Ideal R, M.IsMaximal ∧ P ≤ M

/-- Question 1 (some maximal ideal of `Ba₁[0, 1]` is none of the `M¹_x`) and Question 2
(`Ba₁[0, 1]` is a PM-ring) both have the answer "yes". -/
theorem main : (∃ M : Ideal Ba1, M.IsMaximal ∧ ∀ x : I01, M ≠ M1 x) ∧ IsPMRing Ba1 := by
  sorry

end OMA.S_mo_104141
