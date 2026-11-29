import Mathlib

/-!
# Difference bases in simple cyclic groups

Source: https://mathoverflow.net/questions/264072
Credit: @timlantin

MathOverflow question 264072 by Taras Banakh (2017-03-08). The source defines: a subset `B` of an
abelian group `G` is a difference-basis if `B - B = G`; for a finite group `G`, `Δ(G)` is the
smallest cardinality of a difference basis of `G`; `C_n` is the cyclic group of order `n`. Then,
verbatim:

  Given a prime number $p$ and a generator $g$ of the (cyclic) multiplicative group
  $\mathbb Z_p^*$ of the field $\mathbb Z_p=\mathbb Z/p\mathbb Z$, let $\beta(p)$ be the smallest
  number $k$ such that the set $B_k=\{g^i:1\le i\le k\}$ is a difference-basis for $\mathbb Z_p$.

  Problem D: Is $\beta(p)-\Delta(C_p)\le 1$ for all prime numbers $p$?

Which part is formalized. The question has four parts. Problems N, P and B ask whether
`Δ(C_n)/√n`, `Δ(C_p)/√p` and `β(p)/√p` tend to `1`; they are asymptotic and, as far as the source
page shows, open. Problem D is the one precise, non-asymptotic sub-question, and it is the one
that the answer on the page addresses: the community-wiki answer by Mamuka Jibladze
(https://mathoverflow.net/a/264119) reports `β(37) = 9` and `Δ(C_37) = 7`. This file states
Problem D, as the claim that the answer to it is yes.

Reading choices.
* `C_p` is written in the source as the group of complex `p`-th roots of unity. `Δ` only depends
  on the group up to isomorphism, so the additive group `ZMod p` is used; this is also the group
  in which the source takes the sets `B_k`.
* The source lets `β(p)` depend on a generator `g` without saying which one. Here `β(p)` is the
  minimum over all generators `g` of the least `k` for which `B_k` is a difference-basis. This is
  the reading under which `β` is a function of `p` alone, it is the reading the answer uses
  (the answer says the outcome differs between generators and takes the smallest), and it agrees
  with the table of values in the source for the odd primes `p ≤ 19` (for example `β(17) = 5` is
  the minimum; some generators of `ZMod 17` need `6`). It is the weakest form of the claim:
  if it fails at `p`, then the bound fails at `p` for every choice of generator.
* Exponents run over `1 ≤ i ≤ k`, as in the source, and a difference-basis means `B - B = G`.
* `β(p) - Δ(C_p) ≤ 1` is written `β(p) ≤ Δ(C_p) + 1`, to avoid truncated subtraction.
* At `p = 2` the only generator is `1`, every `B_k` is `{1}`, and no `B_k` is a difference-basis,
  so the set defining `β(2)` is empty and `beta 2 = 0` here (the source lists `β(2) = 2`). The
  inequality holds at `p = 2` either way, so this does not affect the truth of the statement.
-/

namespace OMA.S_mo_264072

/-- `B` is a difference-basis of the abelian group `G`: `B - B = G`. -/
def IsDifferenceBasis {G : Type*} [AddCommGroup G] (B : Set G) : Prop :=
  ∀ x : G, ∃ a ∈ B, ∃ b ∈ B, x = a - b

/-- `Δ(G)`: the smallest cardinality of a difference-basis of `G`. -/
noncomputable def Delta (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {k : ℕ | ∃ B : Finset G, B.card = k ∧ IsDifferenceBasis (B : Set G)}

/-- The set `B_k = {g^i : 1 ≤ i ≤ k}` inside `ZMod p`. -/
def powerSet (p : ℕ) (g : (ZMod p)ˣ) (k : ℕ) : Set (ZMod p) :=
  {x : ZMod p | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ x = ((g ^ i : (ZMod p)ˣ) : ZMod p)}

/-- `β(p)`: the smallest `k` such that `B_k` is a difference-basis of `ZMod p` for some generator
`g` of the multiplicative group, i.e. the minimum over generators of the least such `k`. -/
noncomputable def beta (p : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ g : (ZMod p)ˣ, Subgroup.zpowers g = ⊤ ∧ IsDifferenceBasis (powerSet p g k)}

theorem main : ∀ p : ℕ, p.Prime → beta p ≤ Delta (ZMod p) + 1 := by
  sorry

end OMA.S_mo_264072
