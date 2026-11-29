import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! The odd-order two-Hamilton construction. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1

open SimpleGraph Multiset AlspachConjecture
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    ((∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 4 ≤ w → w ≤ 8 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)) →
    (∀ (w x y z l : ℕ) (E : Multiset ℕ), (3 ≤ w ∧ w ≤ 8) → 2*w+1 ≤ n → (l=0 ∨ (w=3 ∧ l=1)) → E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w=5 → 0<y+z+E.sum) → let m := r x 3 + r y 4 + r z 5 + E + r l n; m.sum=w*n → R (G (J w)) m) →
    ∀ a : Multiset ℕ, (∀ x ∈ a, 3 ≤ x ∧ x ≤ n) → a.sum = n.choose 2 → 2 ≤ a.count n →
    ((a.filter (fun x => 6 ≤ x ∧ x < n)).card ≤ 1 ∧
       (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
       (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
       (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
       (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
       (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n))), IsCycleDecomposition _ C ∧ lengths C = a

def H2 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    (∀ d : ℕ, 0 < d → 2*(d+1) < n → R (G {d,d+1}) (r 2 n)) → ∀ w t q h : ℕ, 4 ≤ w → w ≤ 8 → 2 ≤ h → w+3*t+4*q+h=n/2 → ¬(w=7 ∧ h=2 ∧ ((n=25 ∧ t=1) ∨ (n=31 ∧ t=2))) → (w=8 → q=0 ∧ h=2 ∧ t≠1 ∧ t≠2) → R (G (J w))ᶜ (r (t*n) 3 + r (q*n) 4 + r (0*n) 5 + r h n)

def H3 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), (3 ≤ w ∧ w ≤ 5) → 2*w+1 ≤ n → (l=0 ∨ (w=3 ∧ l=1)) → E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w=5 → 0<y+z+E.sum) → let m := r x 3 + r y 4 + r z 5 + E + r l n; m.sum=w*n → R (G (J w)) m

def H4 : Prop :=
  ∀ (n : ℕ), Odd n → 15 ≤ n → ∀ [NeZero n],
    let G := fun (S : Finset ℕ) => circulantGraph (G := Fin n) {d | d.val ∈ S}
    let J := fun w : ℕ => if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) =>
      ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C = m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), (6 ≤ w ∧ w ≤ 8) → 2*w+1 ≤ n → (l=0 ∨ (w=3 ∧ l=1)) → E.card ≤ 1 → (∀ k ∈ E, 6 ≤ k ∧ k < n) → (w=5 → 0<y+z+E.sum) → let m := r x 3 + r y 4 + r z 5 + E + r l n; m.sum=w*n → R (G (J w)) m

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1.H1 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1.H1]
  intro assemble mixed left right n ho hn
  let : NeZero n := ⟨by omega⟩
  apply assemble n ho hn (mixed n ho hn)
  intro w x y z l E width
  by_cases low : w ≤ 5
  · exact left n ho hn w x y z l E ⟨width.1,low⟩
  · exact right n ho hn w x y z l E ⟨by omega,width.2⟩

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H1_R1
