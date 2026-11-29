import Mathlib

/-!
# Subgroup of finite index with only one finite conjugacy class

Source: https://mathoverflow.net/questions/249277
Credit: @koolkao

## The problem (as the source states it)

If in group $G$ there are finitely many finite conjugacy classes, is it possible to find some
subgroup of $G$ of finite index which has only one finite conjugacy class? (the class $\{e\}$).

## Formalization notes

* The answer is no (Ian Agol's answer on the thread), so `main` states the negation of the
  claim "every group with finitely many finite conjugacy classes has a finite-index subgroup whose
  only finite conjugacy class is `{e}`".
* `G` ranges over all groups in `Type`, with no further hypothesis (the source assumes none; in
  particular `G` need not be finitely generated).
* "Finitely many finite conjugacy classes of `G`": the set of `c : ConjClasses G` whose carrier is a
  finite set is a finite set.
* "A subgroup `H` of finite index": `H : Subgroup G` with `H.FiniteIndex`. Its conjugacy classes are
  those of `H` itself (conjugation by elements of `H`), i.e. `ConjClasses H`.
* "Only one finite conjugacy class, the class `{e}`": every `c : ConjClasses H` with finite carrier
  equals `1 = ConjClasses.mk 1` (the class `{e}` is always finite, so this says it is the only one).
-/

namespace OMA.S_mo_249277

/-- The answer is no: some group with finitely many finite conjugacy classes has no finite-index
subgroup whose only finite conjugacy class is `{1}`. -/
theorem main : ¬ ∀ (G : Type) [Group G], {c : ConjClasses G | c.carrier.Finite}.Finite →
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ c : ConjClasses H, c.carrier.Finite → c = 1 := by
  sorry

end OMA.S_mo_249277
