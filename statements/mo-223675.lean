import Mathlib

/-!
# A question about a group which has a factor isomorphic to a permutation group

Source: https://mathoverflow.net/questions/223675
Credit: @koolkao

## The problem (as the source states it)

Suppose $G$ is a finite group and $t$ is an involution in $G$. Suppose also that
$\frac{C_G(t)}{\langle t\rangle}\cong \mathbb{S}_{n-2}$ and $C_G(t)$ contains some subgroup
isomorphic with $\mathbb{S}_{n-3}$. Is it true that $\langle t\rangle$ has a complement in
$C_G(t)$?

By complement I mean a subgroup $L$ such that $L\cap \langle t\rangle=1$ and
$C_G(t)=L\langle t\rangle$.

## Formalization notes

* The question is asked for an unspecified `n`; we read it as the claim "for every `n ≥ 3`"
  (`n ≥ 3` so that `S_{n-3}` makes sense) and state that this claim is false (`¬ ∀ n ...`).
  (The answers on MathOverflow show that it holds for `n ≥ 7` and fails for `n = 6`; only the
  failure is stated here.)
* `S_k` is `Equiv.Perm (Fin k)`. An involution is an element `t` with `orderOf t = 2`.
  `C_G(t)` is `Subgroup.centralizer {t}` and `⟨t⟩` is `Subgroup.zpowers t`.
* "`C_G(t)/⟨t⟩ ≅ S_{n-2}`" is stated as: there is a surjective homomorphism
  `C_G(t) →* S_{n-2}` whose kernel is `⟨t⟩` (viewed inside `C_G(t)`), which is equivalent by the
  first isomorphism theorem and avoids a quotient-group instance.
* "`C_G(t)` contains some subgroup isomorphic with `S_{n-3}`": a subgroup `H ≤ C_G(t)` of `G`
  with `H ≃* S_{n-3}`.
* A complement is a subgroup `L ≤ C_G(t)` with `L ⊓ ⟨t⟩ = ⊥` and `L ⊔ ⟨t⟩ = C_G(t)`; since `t` is
  central in `C_G(t)`, `⟨t⟩` is normal there and the join `L ⊔ ⟨t⟩` is the product `L⟨t⟩`.
-/

namespace OMA.S_mo_223675

theorem main : ¬ ∀ n : ℕ, 3 ≤ n → ∀ (G : Type) [Group G] [Finite G] (t : G), orderOf t = 2 →
    (∃ φ : Subgroup.centralizer {t} →* Equiv.Perm (Fin (n - 2)), Function.Surjective φ ∧
      φ.ker = (Subgroup.zpowers t).subgroupOf (Subgroup.centralizer {t})) →
    (∃ H : Subgroup G, H ≤ Subgroup.centralizer {t} ∧ Nonempty (H ≃* Equiv.Perm (Fin (n - 3)))) →
    ∃ L : Subgroup G, L ≤ Subgroup.centralizer {t} ∧ L ⊓ Subgroup.zpowers t = ⊥ ∧
      L ⊔ Subgroup.zpowers t = Subgroup.centralizer {t} := by
  sorry

end OMA.S_mo_223675
