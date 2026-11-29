import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! The odd-order two-Hamilton construction. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H4_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), (6 ≤ w ∧ w ≤ 6) → 2*w+1 ≤ n → (l=0 ∨ (w=3 ∧ l=1)) → E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w=5 → 0<y+z+E.sum) → let m := r x 3 + r y 4 + r z 5 + E + r l n; m.sum=w*n → R (G (J w)) m

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), (7 ≤ w ∧ w ≤ 7) → 2*w+1 ≤ n → (l=0 ∨ (w=3 ∧ l=1)) → E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w=5 → 0<y+z+E.sum) → let m := r x 3 + r y 4 + r z 5 + E + r l n; m.sum=w*n → R (G (J w)) m

def H3 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), (8 ≤ w ∧ w ≤ 8) → 2*w+1 ≤ n → (l=0 ∨ (w=3 ∧ l=1)) → E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w=5 → 0<y+z+E.sum) → let m := r x 3 + r y 4 + r z 5 + E + r l n; m.sum=w*n → R (G (J w)) m

theorem main : H1 → H2 → H3 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1.H4]
  intro a b c n odd hn inst w x y z l E width
  by_cases upper : w ≤ 6
  · exact a n odd hn w x y z l E ⟨by omega,upper⟩
  by_cases upper : w ≤ 7
  · exact b n odd hn w x y z l E ⟨by omega,upper⟩
  exact c n odd hn w x y z l E ⟨by omega,width.2⟩

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H4_R1
