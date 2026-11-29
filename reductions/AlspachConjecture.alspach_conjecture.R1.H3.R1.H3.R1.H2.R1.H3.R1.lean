import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Even-order cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 3 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), 4 ≤ w ∧ w ≤ 4 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), 5 ≤ w ∧ w ≤ 7 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

def H4 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), 8 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1.H3 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1.H3]
  intro a b c d n ev hn inst w x y z l E width
  by_cases low : w ≤ 3
  · exact a n ev hn w x y z l E ⟨by omega,low⟩
  by_cases low : w ≤ 4
  · exact b n ev hn w x y z l E ⟨by omega,low⟩
  by_cases low : w ≤ 7
  · exact c n ev hn w x y z l E ⟨by omega,low⟩
  exact d n ev hn w x y z l E ⟨by omega,width.2⟩

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H3_R1
