import Mathlib

/-!
# Commuting graph automorphisms for Schreier graphs

Source: https://mathoverflow.net/questions/140065
Credit: @joaonevess

The question, quoted: "Let `G = ⟨g₁, g₂⟩` denote the free group of rank 2. For a subgroup `H`
of `G` consider the quotient graph with vertex set `H \ G` of right cosets, where `Hg` and `Hg'`
are connected by an edge if `H g gᵢ^{±1} = Hg'` for `i = 1` or `i = 2`. Does there exist a
transitive action on `H \ G`, which commutes with each of the mappings given by
right-multiplication with `g₁^{±1}` or `g₂^{±1}` on `H \ G`? [...] the answer is "yes" for all
normal subgroups (left and right multiplication commute). So, for which subgroups is the answer
"yes"?"

The answer settled here: exactly for the normal subgroups. The one posted answer (R W) says that
in general the answer is "no"; the characterization follows from a short argument. If a
transitive action commutes with the right multiplications, an element `k` moving the coset `H`
to `Hg` must send `Hx` to `Hgx` for every `x`, and this is well defined on cosets only when
`g H g⁻¹ ⊆ H`; transitivity gives this for every `g`.

How the notions are read:
* `G` is `FreeGroup (Fin 2)` with free generators `g₁ = of 0` and `g₂ = of 1`.
* `H \ G` is the type of right cosets `Hg`, i.e. the quotient of `G` by the relation
  `QuotientGroup.rightRel H` (`x ~ y ↔ y * x⁻¹ ∈ H`).
* The mapping "right-multiplication with `g`" on `H \ G` is `Hx ↦ Hxg` (`rightMul H g`).
* "A transitive action on `H \ G`" is an action (`MulAction`) of some group `K` on `H \ G` that is
  transitive (`MulAction.IsPretransitive`). It "commutes with each of the mappings" when
  `k • (c * g) = (k • c) * g` for every `k`, every coset `c` and each `g ∈ {g₁, g₁⁻¹, g₂, g₂⁻¹}`.
* `AnswerIsYes H` says that such an action exists; `main` states that this holds exactly when
  `H` is a normal subgroup.
-/

namespace OMA.S_mo_140065

/-- The free group of rank 2. -/
abbrev G : Type := FreeGroup (Fin 2)

/-- The first free generator. -/
def g₁ : G := FreeGroup.of 0

/-- The second free generator. -/
def g₂ : G := FreeGroup.of 1

/-- The right cosets `H \ G = {Hg}`. -/
abbrev RightCosets (H : Subgroup G) : Type := Quotient (QuotientGroup.rightRel H)

/-- Right multiplication with `g` on `H \ G`: `Hx ↦ Hxg`. -/
def rightMul (H : Subgroup G) (g : G) : RightCosets H → RightCosets H :=
  Quotient.map' (fun x => x * g) (fun a b hab => by
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    simpa [mul_inv_rev, mul_assoc] using hab)

/-- The answer to the question for `H` is "yes": some group acts transitively on `H \ G` and its
action commutes with right multiplication by `g₁`, `g₁⁻¹`, `g₂` and `g₂⁻¹`. -/
def AnswerIsYes (H : Subgroup G) : Prop :=
  ∃ (K : Type) (_ : Group K) (_ : MulAction K (RightCosets H)),
    MulAction.IsPretransitive K (RightCosets H) ∧
    ∀ g ∈ ({g₁, g₁⁻¹, g₂, g₂⁻¹} : Set G), ∀ (k : K) (c : RightCosets H),
      k • rightMul H g c = rightMul H g (k • c)

/-- The answer is "yes" exactly for the normal subgroups `H` of `G`. -/
theorem main : ∀ H : Subgroup G, AnswerIsYes H ↔ H.Normal := by
  sorry

end OMA.S_mo_140065
