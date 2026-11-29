import OMAReductions.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Even-order cycle decompositions. -/

namespace OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1

open SimpleGraph AlspachConjecture Multiset
open scoped Classical

def H1 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w h : ℕ, 2≤w → w≤3 → 1≤h → w+h=n/2-1 → F w (r h n)

def H2 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w t q h : ℕ, 4≤w → w≤7 → 2≤h → w+3*t+4*q+h=n/2-1 → ¬(n=26 ∧ w=7 ∧ t=1 ∧ h=2) → (¬(w=4 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=7 ∧ t=1 ∧ q=0 ∧ h=3) ∧ ¬(w=6 ∧ t=0 ∧ q=0)) → F w (r (t*n) 3+r (q*n) 4+r (0*n) 5+r h n)

def H3 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w s h : ℕ, 4≤w → w≤8 → 2≤h → w+5*s+h=n/2-1 → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → F w (r (0*n) 3+r (0*n) 4+r (s*n) 5+r h n)

def H4 : Prop :=
  ∀ (n : ℕ), Even n → 16 ≤ n → ∀ [NeZero n],
    let K := completeGraph (Fin n)
    let G := fun w : ℕ => circulantGraph (G := Fin n) {d | d.val ∈ (if w=5 ∨ w=6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w)}
    let R := fun (g : SimpleGraph (Fin n)) (m : Multiset ℕ) => ∃ C : Multiset (Cycle g), IsCycleDecomposition g C ∧ lengths C=m
    let r := Multiset.replicate (α := ℕ)
    let F := fun w (b : Multiset ℕ) => ∃ J : K.Subgraph, J.IsPerfectMatching ∧ G w ≤ K \ J.spanningCoe ∧ R ((K \ J.spanningCoe) \ G w) b
    ∀ w t s h : ℕ, 2≤h → w+3*t+5*s+h=n/2-1 → (w=6 ∧ t=0 ∧ s=0 ∨ w=8 ∧ t=0 ∧ s=1 ∨ (w=4 ∨ w=7) ∧ t=1 ∧ s=0 ∧ h=3) → F w (r (t*n) 3+r (0*n) 4+r (s*n) 5+r h n)

theorem main : H1 → H2 → H3 → H4 → OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1.H4]
  intro tail mixed pentagon exceptional n ev hn inst w t q s h width sum mode bad
  rcases mode with ⟨hi,rfl,rfl,rfl,hh⟩ | ⟨lo,hh,mode⟩
  · simpa using tail n ev hn w h width.1 hi hh (by omega)
  rcases mode with ⟨rfl,hi⟩ | ⟨rfl,rfl⟩
  · by_cases special : (w=4 ∨ w=7) ∧ t=1 ∧ q=0 ∧ h=3 ∨ w=6 ∧ t=0 ∧ q=0
    · have zero : q=0 := by rcases special with h|h <;> tauto
      subst q
      exact exceptional n ev hn w t 0 h hh (by omega) (by tauto)
    exact mixed n ev hn w t q h lo hi hh (by omega) bad (by tauto)
  · by_cases special : w=6 ∧ s=0 ∨ w=8 ∧ s=1
    · exact exceptional n ev hn w 0 s h hh (by omega) (by tauto)
    exact pentagon n ev hn w s h lo width.2 hh (by omega) (by tauto) (by tauto)

end OMA.R_AlspachConjecture_alspach_conjecture_R1_H3_R1_H3_R1_H2_R1_H4_R1
