import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H2.R2.H3.R1.H4.R1
-- Credit: @RGerhardt-Pressmind

/-!
Four source contradictions eliminate all companion indices through 2000.
A modular power witness forces a prime or an odd divisor into the companion.
Its input and its successive prime shifts exclude whole two-adic or odd
coindex classes of the exponent, independently of either support size.
The normalized 257-source has a fixed weighted residue at 128 and a pure-order
prime within seven dyadic levels. The open problem concerns adjacent gaps at larger indices.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1_H4_R1
open Finset

/-- Eliminate the four reconstructed records between 1001 and 2000. -/
def H1 : Prop := ∀ (j e a : ℕ) (w : ℕ×ℕ) (U V : Finset ℕ),
  1000<j → (257^j:ℕ).log2≤a → 488≤a → j≤e →
  Disjoint U V → 607∉U∪V → 991∉U∪V →
  (∀p∈U∪V,607≤p ∧ p.Prime ∧ ¬3∣p+1 ∧ ¬5∣p+1 ∧ ¬7∣p+1) →
  w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)) →
  (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-(257^j:ℕ).log2)*257^j*w.2*(∏r∈U,r) →
  (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^((257^j:ℕ).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) →
  2000<j

/-- Reject complete exponent classes using the registered odd source and its prime shifts. -/
def H2 : Prop := ∀(j e : ℕ)(V : Finset ℕ)(w : ℕ×ℕ),
  (∀r∈V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
  w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)) →
  (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^((257^j).log2+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) →
  ((∀tm∈({(10,59),(10,71),(10,73),(10,79),(10,97),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,13),(19,25),(20,1),(21,1),(22,5),(22,11),(23,3),(23,7),(23,25),(23,31),(24,1),(25,3),(25,7),(25,13),(25,17),(25,29),(26,13),(27,5),(27,23),(29,3),(29,29),(29,31),(30,3),(30,7),(30,13),(31,7),(31,13),(31,23),(32,5),(32,9),(32,11),(32,31),(33,9),(33,11),(33,25),(34,3),(35,11),(36,1),(43,1),(45,1),(48,1),(52,1),(91,1),(93,1),(110,1),(118,1),(161,1),(194,1),(205,1),(250,1),(271,1),(273,1),(28,1),(42,1)}:Finset (ℕ×ℕ)),2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e) ∧ (∀t u:ℕ,9≤t → Odd u → e=2^t*u →
     let N:=(257^e+1)/2
     let S:=V.filter (fun p=>p∣N)
     Squarefree N ∧ (∏p∈S,p)=N ∧ (∀p∈S,2^(t+1)∣p-1) ∧ (∑p∈S,(p-1)/2^(t+1))%128=64 ∧
     ∃p∈S,p∣(257^(2^t)+1)/2 ∧ orderOf (257:ZMod p)=2^(t+1) ∧ t+1≤padicValNat 2 (p-1) ∧ padicValNat 2 (p-1)≤t+7))

/-- Bound the number of adjacent gaps after all window and exponent exclusions. -/
def H3 : Prop :=
  ∀ V : Finset ℕ,
    let s := fun p : ℕ => ∑r∈V,(r+1).factorization p
    let L := 5*s 31+8*s 223+10*s 607
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (23-L,4196191/(31^s 31*223^s 223*607^s 607))
    let e := j+s 257
    let d := (257^j).log2
    ∃ g : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    2000<j → ((∀tm∈({(10,59),(10,71),(10,73),(10,79),(10,97),(11,1),(12,1),(13,1),(14,1),(15,1),(16,1),(17,1),(18,1),(19,13),(19,25),(20,1),(21,1),(22,5),(22,11),(23,3),(23,7),(23,25),(23,31),(24,1),(25,3),(25,7),(25,13),(25,17),(25,29),(26,13),(27,5),(27,23),(29,3),(29,29),(29,31),(30,3),(30,7),(30,13),(31,7),(31,13),(31,23),(32,5),(32,9),(32,11),(32,31),(33,9),(33,11),(33,25),(34,3),(35,11),(36,1),(43,1),(45,1),(48,1),(52,1),(91,1),(93,1),(110,1),(118,1),(161,1),(194,1),(205,1),(250,1),(271,1),(273,1),(28,1),(42,1)}:Finset (ℕ×ℕ)),2^tm.1∣e → tm.2∣e → 2^(tm.1+1)∣e) ∧ (∀t u:ℕ,9≤t → Odd u → e=2^t*u →
     let N:=(257^e+1)/2
     let S:=V.filter (fun p=>p∣N)
     Squarefree N ∧ (∏p∈S,p)=N ∧ (∀p∈S,2^(t+1)∣p-1) ∧ (∑p∈S,(p-1)/2^(t+1))%128=64 ∧
     ∃p∈S,p∣(257^(2^t)+1)/2 ∧ orderOf (257:ZMod p)=2^(t+1) ∧ t+1≤padicValNat 2 (p-1) ∧ padicValNat 2 (p-1)≤t+7)) → ((e%2048=1024 → ∀m∈({3,13,17,19,23,29,49}:Finset ℕ), ¬m∣e) ∧
     (2^20∣e → 2^22∣e) ∧ (2^24∣e → 2^25∣e)) →
    a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e →
    Disjoint U V → 607∉U∪V → 991∉U∪V → (∀r∈U∪V,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    j=1+∑r∈U,(r+1).factorization 257 → w∈({(0,1),(10,607),(8,223),(5,31),(18,607*223),(15,607*31),(13,223*31),(23,4196191)}:Finset (ℕ×ℕ)) →
    (2^a+1)*2^w.1*(∏r∈U,(r+1))=2^(a-d)*257^j*w.2*(∏r∈U,r) →
    (257^e+1)*2^(23-w.1)*(∏r∈V,(r+1))=2^(d+1)*257^(e-j)*(4196191/w.2)*(∏r∈V,r) →
    (((U.sort (· ≤ ·)).zip (U.sort (· ≤ ·)).tail).filter (fun xy => decide (¬xy.1 ∣ xy.2+1))).length ≤ g

set_option maxRecDepth 16384 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1.H4 := by
  intro lower sieve remaining V
  obtain ⟨g,bound⟩ := remaining V
  refine ⟨g,?_⟩
  intro a U large prior residue da floor ep power je dis no607 no991 pr index wm binary companion
  have high := lower _ _ a _ U V large da floor je dis no607 no991 pr wm binary companion
  have phases := sieve _ _ V _ (fun p hp => pr p (Finset.mem_union_right U hp)) wm companion
  exact bound a U high phases prior residue da floor ep power je dis no607 no991 pr index wm binary companion

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H3_R1_H4_R1
