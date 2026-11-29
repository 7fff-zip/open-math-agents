import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Even-order cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    let M := fun m => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) m
    (∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m) →
    (∀ w t q s h : ℕ, 2 ≤ w ∧ w ≤ 8 → w+3*t+4*q+5*s+h=n/2-1 → ((w≤3 ∧ t=0 ∧ q=0 ∧ s=0 ∧ 1≤h) ∨ (4≤w ∧ 2≤h ∧ (s=0 ∧ w≤7 ∨ t=0 ∧ q=0))) → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → F w (r (t*n) 3+r (q*n) 4+r (s*n) 5+r h n)) →
    (∀ x h : ℕ, 2≤h → 3*x+h*n=n.choose 2-n/2 → M (r x 3+r h n)) →
    (∀ (x : ℕ) (b : Multiset ℕ), n%6=4 → 3*x+5=5*n → F 5 b → M ((r x 3+{5})+b)) →
    (n=26 → ∀ (x y z : ℕ) (E : Multiset ℕ), z≤2 → E.card≤1 → (∀ k∈E, 6≤k ∧ k<n) → let m := r x 3+r y 4+r z 5+E+r 0 n; m.sum=7*n → M (m+(r n 3+r 0 4+r 0 5+r 2 n))) →
    ∀ a : Multiset ℕ, (∀ k∈a, 3≤k ∧ k≤n) → a.sum=n.choose 2-n/2 → 2≤a.count n → ((a.filter (fun k => 6 ≤ k ∧ k<n)).card ≤ 1 ∧
  (3 ≤ a.count 5 → 2 * a.count 4 + 6 ≤ n) ∧
  (2 ≤ a.count 5 → 3 * a.count 3 + 10 ≤ n) ∧
  (1 ≤ a.count 4 → 1 ≤ a.count 5 → 3 * a.count 3 + 9 ≤ n) ∧
  (1 ≤ a.count 4 → ∀ x : ℕ, n ≤ x + 2 → x < n → a.count x = 0) ∧
  (1 ≤ a.count 5 → ∀ x : ℕ, n ≤ x + 4 → x < n → a.count x = 0)) → ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) a

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    let M := fun m => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) m
    (∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m) →
    (∀ w t q s h : ℕ, 2 ≤ w ∧ w ≤ 8 → w+3*t+4*q+5*s+h=n/2-1 → ((w≤3 ∧ t=0 ∧ q=0 ∧ s=0 ∧ 1≤h) ∨ (4≤w ∧ 2≤h ∧ (s=0 ∧ w≤7 ∨ t=0 ∧ q=0))) → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → F w (r (t*n) 3+r (q*n) 4+r (s*n) 5+r h n)) →
    ∀ x h : ℕ, 2≤h → 3*x+h*n=n.choose 2-n/2 → M (r x 3+r h n)

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    let M := fun m => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) m
    ∀ (x : ℕ) (b : Multiset ℕ), n%6=4 → 3*x+5=5*n → F 5 b → M ((r x 3+{5})+b)

def H4 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let M := fun m => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ R (K \ J.spanningCoe) m
    (∀ (w x y z l : ℕ) (E : Multiset ℕ), 3 ≤ w ∧ w ≤ 8 → 2*w+1 ≤ n → (w=7 → 20 ≤ n) → (l=0 ∨ w=3 ∧ l=1) → E.card ≤ 1 → (∀ k∈E, 6 ≤ k ∧ k<n) → (w=5 → E=0 → x%10≠5 ∨ y≠0 ∨ 2≤z) → let m := r x 3+r y 4+r z 5+E+r l n; m.sum=w*n → R (G w) m) →
    n=26 → ∀ (x y z : ℕ) (E : Multiset ℕ), z≤2 → E.card≤1 → (∀ k∈E, 6≤k ∧ k<n) → let m := r x 3+r y 4+r z 5+E+r 0 n; m.sum=7*n → M (m+(r n 3+r 0 4+r 0 5+r 2 n))

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1.H2 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1.H2]
  intro assemble pure five special n ev hn inst small bulk
  exact assemble n ev hn small bulk (pure n ev hn small bulk) (five n ev hn) (special n ev hn small)

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1
