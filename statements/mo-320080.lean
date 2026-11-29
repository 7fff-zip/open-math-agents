import Mathlib

/-!
# Lie-algebra-like relation for totally symmetric 4-tensors

Source: https://mathoverflow.net/questions/320080/lie-algebra-like-relation-for-totally-symmetric-4-tensors
Credit: @xor2k

The question (MathOverflow 320080) reads:
  There are many totally symmetric real 4-tensors, T_{ijkl}, which satisfy the relation
    T_{ijmn}T_{mnkl} + T_{ikmn}T_{mnjl} + T_{ilmn}T_{mnjk} = c T_{ijkl}
  with some constant c. [...]
  What I was wondering if anything is known about some special solutions of this quadratic
  equation. Specifically, is there a solution such that the associated quartic monomial is
  positive semi-definite and also it has non-trivial zeros:
    T_{ijkl} x_i x_j x_k x_l >= 0 for all x
    T_{ijkl} x_{0i} x_{0j} x_{0k} x_{0l} = 0 for some x_0 /= 0
  I've been trying to find an example but couldn't so was thinking that maybe no such 4-tensor
  exists.

What is stated: the answer YES to this question, in every dimension n >= 2. The only answer on
the page (score 2) gives such solutions (sums of fourth tensor powers of vectors spanning a
proper subspace), so the page already settles it; the simplest one, the fourth tensor power of
a unit coordinate vector, is the witness of the proof.

Reading choices:
* The underlying space is the real space of dimension n with indices in `Fin n`; the question
  fixes no dimension, and `main` asserts existence for every n >= 2. (For n = 1 the two
  conditions force T = 0, so only the trivial solution exists there.)
* Repeated indices m, n are summed (Einstein convention), as in the relation of the question.
* The zero tensor satisfies all conditions trivially (with any c); the question asks for a
  genuine example, so `main` requires T /= 0.
* Totally symmetric: T is invariant under the transpositions of adjacent index slots, which
  generate all permutations of the four slots.
* c is some real constant, existentially quantified together with T.
-/

namespace OMA.S_mo_320080

/-- A real 4-tensor on the `n`-dimensional real space. -/
abbrev Tensor4 (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

/-- Total symmetry: invariance under swapping any two adjacent index slots. -/
def IsTotallySymmetric {n : ℕ} (T : Tensor4 n) : Prop :=
  ∀ i j k l : Fin n,
    T i j k l = T j i k l ∧ T i j k l = T i k j l ∧ T i j k l = T i j l k

/-- The quadratic relation `T_{ijmn}T_{mnkl} + T_{ikmn}T_{mnjl} + T_{ilmn}T_{mnjk} = c T_{ijkl}`,
with summation over the repeated indices `m, n`. -/
def SatisfiesRelation {n : ℕ} (T : Tensor4 n) (c : ℝ) : Prop :=
  ∀ i j k l : Fin n,
    (∑ m, ∑ p, T i j m p * T m p k l) + (∑ m, ∑ p, T i k m p * T m p j l) +
      (∑ m, ∑ p, T i l m p * T m p j k) = c * T i j k l

/-- The associated quartic form `T_{ijkl} x_i x_j x_k x_l`. -/
def quartic {n : ℕ} (T : Tensor4 n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j k l * x i * x j * x k * x l

/-- In every dimension `n ≥ 2` there is a nonzero totally symmetric real 4-tensor satisfying
the relation for some constant `c`, whose quartic form is positive semi-definite and has a
nontrivial zero. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∃ (T : Tensor4 n) (c : ℝ),
      IsTotallySymmetric T ∧ T ≠ 0 ∧ SatisfiesRelation T c ∧
        (∀ x : Fin n → ℝ, 0 ≤ quartic T x) ∧ ∃ x₀ : Fin n → ℝ, x₀ ≠ 0 ∧ quartic T x₀ = 0 := by
  sorry

end OMA.S_mo_320080
