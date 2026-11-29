import Mathlib

/-!
# Proof of Crapo's complementation theorem

Source: https://mathoverflow.net/questions/437641
Credit: @xor2k

The question (MathOverflow 437641) reads:
  In Crapo's work 'Möbius inversion in lattices,' he gave a second proof of his complementation
  theorem: $$ \mu(0,1) = \sum_{x, y \in s^\perp} \mu(0,x) \zeta(x, y) \mu(y,1)$$ where $s$ is an
  arbitrary element of the lattice $L$ and $s^\perp$ is the set of the complements of $s$.
  The proof claims that a set $A$ disjoint from $s^\perp \cup \{0\}$ spans $L$ (i.e., $\inf A = 0$
  and $\sup A = 1$) iff $A \cup \{0\}$ spans $L$. The only if part is clear but I cannot understand
  why the if part is true. For example, taking $A = 1$ would yield a counterexample?

What is stated: the claim of the proof as the question quotes it, for every finite lattice `L`,
every element `s` and every set `A` of elements of `L`: if `A` is disjoint from `s^⊥ ∪ {0}`, then
`A` spans `L` if and only if `A ∪ {0}` spans `L`. (The question asks whether `A = {1}` refutes the
if part; a disproof of `main` with `A = {1}` answers yes.) The complementation theorem itself is a
premise of the post and is not stated.

Conventions:
* A finite lattice is a type with a `CompleteLattice` structure that is `Finite` (a finite
  nonempty lattice is complete, so `inf A` and `sup A` exist for every subset); `0` and `1` are
  `⊥` and `⊤`.
* `A` spans `L`: `sInf A = ⊥` and `sSup A = ⊤`, exactly the parenthetical definition of the
  question.
* `s^⊥ = {x | IsCompl s x}`: the elements `x` with `s ⊓ x = 0` and `s ⊔ x = 1`.
* `A = 1` in the question is read as the one-element set `A = {1}`.
-/

namespace OMA.S_mo_437641

/-- `A` spans `L`: `inf A = 0` and `sup A = 1`. -/
def Spans {L : Type} [CompleteLattice L] (A : Set L) : Prop :=
  sInf A = ⊥ ∧ sSup A = ⊤

/-- `s^⊥`: the set of complements of `s`. -/
def compls {L : Type} [CompleteLattice L] (s : L) : Set L :=
  {x | IsCompl s x}

/-- The claim of Crapo's proof as quoted in the question: a set `A` disjoint from `s^⊥ ∪ {0}`
spans `L` if and only if `A ∪ {0}` spans `L`. -/
theorem main : ∀ (L : Type) [CompleteLattice L] [Finite L] (s : L) (A : Set L),
    Disjoint A (compls s ∪ {⊥}) → (Spans A ↔ Spans (A ∪ {⊥})) := by
  sorry

end OMA.S_mo_437641
