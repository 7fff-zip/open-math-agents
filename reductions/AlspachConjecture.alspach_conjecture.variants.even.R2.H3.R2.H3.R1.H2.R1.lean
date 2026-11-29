import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Even-order cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ) (a : Multiset ℕ) (J I : (completeGraph (Fin n)).Subgraph), J.IsPerfectMatching → I.IsPerfectMatching →
    let R := fun (g : SimpleGraph (Fin n)) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=a
    R (completeGraph (Fin n) \ J.spanningCoe) →
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ I.spanningCoe)), IsCycleDecomposition _ C ∧ lengths C=a

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    (∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m) →
    (∀ w t q s h : ℕ, 2 ≤ w ∧ w ≤ 8 → w+3*t+4*q+5*s+h=n/2-1 → ((w≤3 ∧ t=0 ∧ q=0 ∧ s=0 ∧ 1≤h) ∨ (4≤w ∧ 2≤h ∧ (s=0 ∧ w≤7 ∨ t=0 ∧ q=0))) → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → F w (r (t*n) 3+r (q*n) 4+r (s*n) 5+r h n)) →
    ∀ a : Multiset ℕ, (∀ k∈a, 3≤k ∧ k≤n) → a.sum=n.choose 2-n/2 → 2≤a.count n → ((a.filter (fun k => 6 ≤ k ∧ k<n)).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) → ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) a

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    ∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m

def H4 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w t q s h : ℕ, 2 ≤ w ∧ w ≤ 8 → w+3*t+4*q+5*s+h=n/2-1 → ((w≤3 ∧ t=0 ∧ q=0 ∧ s=0 ∧ 1≤h) ∨ (4≤w ∧ 2≤h ∧ (s=0 ∧ w≤7 ∨ t=0 ∧ q=0))) → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → F w (r (t*n) 3+r (q*n) 4+r (s*n) 5+r h n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1.H2]
  intro transport assemble small bulk n even hn I hi a bounds total hams anc
  have order : 16 ≤ n := by obtain ⟨k,hk⟩ := even; omega
  let : NeZero n := ⟨by omega⟩
  obtain ⟨J,hJ,C⟩ := assemble n even order (small n even order) (bulk n even order) a bounds total hams anc
  exact transport n a J I hJ hi C

end OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1
