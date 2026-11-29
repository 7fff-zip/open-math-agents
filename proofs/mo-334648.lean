import OMAStatements.S_mo_334648
import Mathlib

namespace OMA.P_mo_334648
open OMA.S_mo_334648

abbrev V := Fin 4 ⊕ Fin 4

def σW : Equiv.Perm (Fin 4) := ⟨![2, 0, 3, 1], ![1, 3, 0, 2], by decide, by decide⟩

instance (i : Fin 4) : DecidablePred (CycAdj 4 i) := fun _ => inferInstanceAs (Decidable (_ ∨ _))

instance : DecidableRel (prism 4 σW).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable (i ≠ j ∧ CycAdj 4 i j))
  | .inr i, .inr j => inferInstanceAs (Decidable (i ≠ j ∧ CycAdj 4 i j))
  | .inl i, .inr j => inferInstanceAs (Decidable (σW i = j))
  | .inr i, .inl j => inferInstanceAs (Decidable (σW j = i))

def E : Fin 10 → V × V :=
  ![(.inl 0, .inl 1), (.inl 2, .inl 3), (.inr 0, .inr 1), (.inr 1, .inr 2), (.inr 2, .inr 3),
    (.inr 3, .inr 0), (.inl 0, .inr 2), (.inl 1, .inr 0), (.inl 2, .inr 3), (.inl 3, .inr 1)]

end OMA.P_mo_334648

open OMA.S_mo_334648 OMA.P_mo_334648 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334648.main) := by
  intro H
  have hcf : (prism 4 σW).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    revert a b c; decide
  obtain ⟨c, hc⟩ := H 4 σW (by decide) hcf
  have hE : ∀ i j : Fin 10, (prism 4 σW).Adj (E i).1 (E i).2 ∧ (i ≠ j →
      s((E i).1, (E i).2) ≠ s((E j).1, (E j).2) ∧
      ((∃ v : V, v ∈ s((E i).1, (E i).2) ∧ v ∈ s((E j).1, (E j).2)) ∨
       ∃ u v : V, (prism 4 σW).Adj u v ∧ (∃ w : V, w ∈ s((E i).1, (E i).2) ∧ w ∈ s(u, v)) ∧
         (∃ w : V, w ∈ s(u, v) ∧ w ∈ s((E j).1, (E j).2)))) := by decide
  have hinj : Function.Injective (fun i : Fin 10 => c s((E i).1, (E i).2)) := by
    intro i j hij
    by_contra hne
    obtain ⟨hi, hrest⟩ := hE i j
    obtain ⟨hne', hconf⟩ := hrest hne
    refine hc _ hi _ (hE j i).1 hne' ?_ hij
    exact hconf.imp id fun ⟨u, v, huv, h1, h2⟩ => ⟨s(u, v), huv, h1, h2⟩
  exact absurd (Fintype.card_le_of_injective _ hinj) (by decide)
