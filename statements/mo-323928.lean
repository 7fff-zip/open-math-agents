import Mathlib

/-!
# Dimension of fixed vectors of a semi-linear operator

Source: https://mathoverflow.net/questions/323928
Credit: @ivillar

Status: open question (MathOverflow, Zhiyu, 2019-02-23).

Let $L$ be a field with a field embedding $\sigma:L \rightarrow L$, and $K=L^{\sigma}$ be the
fixed field of $\sigma$. For $A \in M_n(L)$ a matrix, consider the set
$X=\{x \in L^n|Ax=\sigma(x) \}$, which is a $K$-vector space, where the action of $\sigma$ on
$L^n$ is just applying $\sigma$ on each coordinate. Do we always have $\dim_{K}X \leq n$ (at least
in the case $L/K$ is algebraic)?

`main` states that the answer is yes, for every field `L`, every embedding `σ` and every `A`
(no algebraicity assumption). A disproof is a counterexample.

Formalization notes:
* A field embedding `L → L` is a ring homomorphism `σ : L →+* L` (automatically injective).
  `fixedField σ` is the subfield `{a | σ a = a}`; it acts on `Lⁿ = Fin n → L` by
  multiplication in each coordinate.
* $\dim_K X \le n$ is stated in the equivalent form: every `K`-linearly independent family
  `v : Fin m → Lⁿ` of solutions of `A x = σ(x)` has `m ≤ n`.
* The follow-up "when is $\dim_K X = n$?" is not formalized.
-/

namespace OMA.S_mo_323928

/-- The fixed field `L^σ = {a ∈ L | σ a = a}` of a field embedding `σ : L → L`. -/
def fixedField {L : Type*} [Field L] (σ : L →+* L) : Subfield L :=
  RingHom.eqLocusField σ (RingHom.id L)

theorem main : ∀ (L : Type) [Field L] (σ : L →+* L) (n m : ℕ)
    (A : Matrix (Fin n) (Fin n) L) (v : Fin m → Fin n → L),
    (∀ i, A.mulVec (v i) = fun k => σ (v i k)) →
    LinearIndependent (fixedField σ) v → m ≤ n := by
  sorry

end OMA.S_mo_323928
