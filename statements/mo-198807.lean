import Mathlib

/-!
# Question about of comeager set

Source: https://mathoverflow.net/questions/198807
Credit: @joaonevess

The question (quoted): "If $G\subseteq 2^{\mathbb{N}}$ is comeager then exist is a partition
$\mathbb{N}=A_0\cup A_1$, $A_0\cap A_1=\emptyset$, and sets $B_i \subseteq A_i$ for $i \in \{0,1\}$,
such that for $A \subseteq \mathbb{N}$, if either $A\cap A_0=B_0$ or $A\cap A_1=B_1$, then
$A \in G$."  The asker wants to know whether this holds and how to obtain the partition.

Which answer settles it: the only answer (score 2) proves the claim, i.e. the answer is YES.
Its argument: a comeager set contains a countable intersection of dense open sets; one builds a
point `x` and blocks `[n_k, n_{k+1})` such that every point agreeing with `x` on a block lies in
the corresponding dense open set; `A_0` is the union of the even blocks, `A_1` of the odd ones,
and `B_i = A_i ∩ x`.

How every notion is read:
* `2^ℕ` is the Cantor space `ℕ → Bool` with the product topology of discrete `Bool`
  (Mathlib's instances).  A subset `A ⊆ ℕ` is identified with the point `A : ℕ → Bool` whose
  set of `true` coordinates is `A`, i.e. `{n | A n = true}`; this identification is a bijection,
  so quantifying over all `A : ℕ → Bool` is quantifying over all `A ⊆ ℕ`.
* "comeager" is Mathlib's notion: `G` is comeager iff its complement is meagre, `IsMeagre Gᶜ`
  (equivalently `G ∈ residual (ℕ → Bool)`: `G` contains a countable intersection of dense open
  sets).
* "partition `ℕ = A₀ ∪ A₁`, `A₀ ∩ A₁ = ∅`" is stated literally (no non-emptiness is asked for).
* `B₀ ⊆ A₀`, `B₁ ⊆ A₁`, and "if either `A ∩ A₀ = B₀` or `A ∩ A₁ = B₁` then `A ∈ G`" are stated
  literally, for every `A ⊆ ℕ`.
-/

namespace OMA.S_mo_198807

theorem main :
    ∀ G : Set (ℕ → Bool), IsMeagre Gᶜ →
      ∃ A₀ A₁ B₀ B₁ : Set ℕ, A₀ ∪ A₁ = Set.univ ∧ A₀ ∩ A₁ = ∅ ∧ B₀ ⊆ A₀ ∧ B₁ ⊆ A₁ ∧
        ∀ A : ℕ → Bool, ({n | A n = true} ∩ A₀ = B₀ ∨ {n | A n = true} ∩ A₁ = B₁) → A ∈ G := by
  sorry

end OMA.S_mo_198807
