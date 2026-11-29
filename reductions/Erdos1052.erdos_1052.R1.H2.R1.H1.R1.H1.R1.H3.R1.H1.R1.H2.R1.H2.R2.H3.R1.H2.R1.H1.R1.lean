import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H3.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H3.R1.H2.R1.H1
-- Credit: @PetrouilFan
--
-- Nested reduction of the step. H1 is the exact target with one substantive extra
-- premise (the primitive-progression divisibility); deleting that premise recovers
-- the target verbatim. H2 is that premise, proved as a bridge from the imported
-- parent theorem primitive_progression (quadratic-reciprocity lift). main composes.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators Classical

/-- The target with the extra premise inlined: drop the premise to get the target verbatim. -/
def H1 : Prop :=
(∀ t p q : ℕ, p.Prime → Odd p → q.Prime → 2^(8*2^t)+1 < p →
    q ∣ (2^(8*2^t*p)+1)/(2^(8*2^t)+1) → 2^(t+5)*p ∣ q-1) →
∀ t : ℕ, ∃ P : ℕ, ∀ p : ℕ, p.Prime → p ≠ 2 → 2^(8*2^t)+1 < p →
    ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime ∧ 3<q) → ∀ k : ℕ,
    ((2^(8*2^t*p)+1)*(3^764+1)*∏ q ∈ S,(q+1)) ∣ 2^k*3^764*∏ q ∈ S,q →
    let d := 8*2^t
    let A := 2^d
    let C := (A^p+1)/(A+1)
    (∃ m : ℕ, t+5 ≤ m ∧ m<d ∧ (∀ q ∈ C.primeFactors, 2^m*p ∣ q-1) ∧
      2^m ∣ (∑ q ∈ C.primeFactors,(q-1)/2^m) + 2^(d-m) ∧
      (let L := C.primeFactors.filter (fun q => (q-1).factorization 2=m)
       2≤L.card ∧ Even L.card)) → p≤P

/-- Extra premise / bridge from the imported parent. -/
def H2 : Prop :=
∀ t p q : ℕ, p.Prime → Odd p → q.Prime → 2^(8*2^t)+1 < p →
    q ∣ (2^(8*2^t*p)+1)/(2^(8*2^t)+1) → 2^(t+5)*p ∣ q-1

/-- H2 is proved from the imported parent, so it is a bridge, not an open problem. -/
lemma bridge_of_parent : H2 := by
  intro t p q pp odd pq large root
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1.primitive_progression pp odd pq large root

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H3_R1_H2_R1_H1_R1
