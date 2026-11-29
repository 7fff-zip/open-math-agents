import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-! The smallest remaining prime distinguishes the three possible continuations
of the third residual q=47 equation. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1
open Finset

def H1 : Prop :=
  ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,7873,18541}:Finset ℕ))) →
    ∃m∈S,m∈({191,281,283}:Finset ℕ) ∧ ∀r∈S,m≤r

def H2 : Prop :=
  ∃ P : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,7873,18541}:Finset ℕ))) →
    191∈S → (∀r∈S,191≤r) → p≤P

def H3 : Prop :=
  ∃ P : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,7873,18541}:Finset ℕ))) →
    281∈S → (∀r∈S,281≤r) → p≤P

def H4 : Prop :=
  ∃ P : ℕ, ∀ (p : ℕ) (S : Finset ℕ),
    let K := (2^(8*p)+1)/257
    p.Prime → 53≤p → (∀t : ℕ,t.Prime → t∣K → t=257 ∨ 32*p∣t-1) →
    (∀r∈S,127<r ∧ r.Prime ∧ r∉({257,331,661}:Finset ℕ)) →
    K*2^42*(∏r∈S,(r+1))=2^(8*p+1)*8631514233*(∏r∈S,r) →
    (∀r∈S,¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑r∈S,(r+1).factorization 3)=2 →
    (∃q∈S,127∣q+1 ∧ (∀r∈S,127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈({761,1523,7873,18541}:Finset ℕ))) →
    283∈S → (∀r∈S,283≤r) → p≤P

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1.H4 := by
  rintro first ⟨A,a⟩ ⟨B,b⟩ ⟨C,c⟩
  refine ⟨max A (max B C),?_⟩
  intro p S
  dsimp only
  intro prime large order ordinary balance shifts costs supplier
  obtain ⟨m,mem,choices,least⟩ := first p S prime large order ordinary balance shifts costs supplier
  simp only [Finset.mem_insert,Finset.mem_singleton] at choices
  rcases choices with rfl | rfl | rfl
  · exact (a p S prime large order ordinary balance shifts costs supplier mem least).trans (le_max_left _ _)
  · exact (b p S prime large order ordinary balance shifts costs supplier mem least).trans
      ((le_max_left B C).trans (le_max_right A _))
  · exact (c p S prime large order ordinary balance shifts costs supplier mem least).trans
      ((le_max_right B C).trans (le_max_right A _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H4_R1
