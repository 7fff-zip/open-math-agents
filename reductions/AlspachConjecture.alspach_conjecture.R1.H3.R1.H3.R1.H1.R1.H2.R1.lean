import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! The odd-order two-Hamilton construction. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 4 ≤ w → w ≤ 5 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 6 ≤ w → w ≤ 6 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

def H3 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 7 ≤ w → w ≤ 7 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

def H4 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 8 ≤ w → w ≤ 8 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1.H2]
  intro a b c d n odd hn inst pairs w t q h lo hi
  by_cases low : w ≤ 5
  · exact a n odd hn pairs w t q h lo low
  by_cases six : w = 6
  · exact b n odd hn pairs w t q h (by omega) (by omega)
  by_cases seven : w = 7
  · exact c n odd hn pairs w t q h (by omega) (by omega)
  exact d n odd hn pairs w t q h (by omega) hi

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H1_R1_H2_R1
