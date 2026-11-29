import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R1.H2.R2.H4.R1.H4.R1
-- Credit: @RGerhardt-Pressmind

/-!
The two fixed-source balances admit an equivalent counting problem. For a fixed
companion set and cutoff, count ordinary source primes above the cutoff whose
successor is a power of two, or has one ordinary odd prime factor. In the latter
case both vertices must be one modulo five with odd valuation at least five
and congruent to one modulo four, or three modulo five with valuation at least
eleven and congruent to three modulo four. The structural step proves that a
bound on this count controls the binary exponent and supplies the reverse
estimate. Every high-valuation vertex in the second phase also reaches a
larger ordinary fork or a parent using a fixed prime from the right side.
The remaining step asks for a uniform count at one fixed cutoff.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1_H4_R1
open Finset

/-- Bound the binary exponent on each class with at most c of these vertices, and bound the count by a/5. -/
def H1 : Prop :=
  ∀ (V : Finset ℕ) (H c : ℕ), ∃A : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let f := fun r p : ℕ => (r+1).factorization p
    let s := fun p => ∑r∈V,f r p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    let o := fun p => (p+1)/2^(f p 2)
    let n := (U.filter fun p => H<p ∧ 5≤f p 2 ∧ Odd (f p 2) ∧ (o p=1 ∨ o p∈U) ∧
      (o p=1 ∨ (p%5=1 ∧ o p%5=1 ∧ f p 2%4=1) ∨
        (p%5=3 ∧ o p%5=3 ∧ f p 2%4=3 ∧ 11≤f p 2))).card
    let E := ∀r∈U,r%5=3 → 4∣r+1 → ∃p∈U,∃q∈U,r≤p ∧ p<q ∧
      Relation.ReflTransGen (fun x y => y∈U ∧ ∃z:ℕ,1≤z ∧ y+1=2^z*x) r p ∧ p%5=3 ∧
      4∣p+1 ∧ p∣q+1 ∧ (¬(257^j*w.2).Coprime (q+1) ∨ 2≤(U.filter fun x=>x∣q+1).card)
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) →
    (7927∈V → (∃!r,r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,f p 257 → 5*n≤a ∧ E ∧ (n≤c → a≤A)

/-- For a fixed companion choose a cutoff and a uniform bound on the exceptional ordinary vertices. -/
def H2 : Prop :=
  ∀ V : Finset ℕ, ∃H c : ℕ, ∀ (a : ℕ) (U : Finset ℕ),
    let f := fun r p : ℕ => (r+1).factorization p
    let s := fun p => ∑r∈V,f r p
    let L := 5*s 19+10*s 991+11*s 1783
    let j := Nat.log 257 (2^(s 2+L+1))
    let w : ℕ×ℕ := (26-L,33572107/(19^s 19*991^s 991*1783^s 1783))
    let e := j+s 257
    let F : Finset ℕ := {4111,7927,8191}
    let B := F∩U
    let C := F∩V
    let t := fun (p : ℕ) (S : Finset ℕ) => if p∈S then 1 else 0
    let k := fun S => 4*t 4111 S+3*t 7927 S+13*t 8191 S
    let P := fun S : Finset ℕ => ∏r∈S,r
    let M := fun S : Finset ℕ => ∏r∈S,(r+1)
    let d := (257^j).log2
    let R := U∪V
    let o := fun p => (p+1)/2^(f p 2)
    let n := (U.filter fun p => H<p ∧ 5≤f p 2 ∧ Odd (f p 2) ∧ (o p=1 ∨ o p∈U) ∧
      (o p=1 ∨ (p%5=1 ∧ o p%5=1 ∧ f p 2%4=1) ∨
        (p%5=3 ∧ o p%5=3 ∧ f p 2%4=3 ∧ 11≤f p 2))).card
    let E := ∀r∈U,r%5=3 → 4∣r+1 → ∃p∈U,∃q∈U,r≤p ∧ p<q ∧
      Relation.ReflTransGen (fun x y => y∈U ∧ ∃z:ℕ,1≤z ∧ y+1=2^z*x) r p ∧ p%5=3 ∧
      4∣p+1 ∧ p∣q+1 ∧ (¬(257^j*w.2).Coprime (q+1) ∨ 2≤(U.filter fun x=>x∣q+1).card)
    2000<j → a%16=8 → d≤a → 488≤a → 0<e → 1024∣e → j≤e → Disjoint U V →
    607∉R → 991∉R → 1783∉R → 4111∈R → (7927∈R ∨ 8191∈R) →
    (∀r∈R,607≤r ∧ r.Prime ∧ ¬3∣r+1 ∧ ¬5∣r+1 ∧ ¬7∣r+1) →
    w∈({(0,1),(5,19),(11,1783),(10,991),(16,19*1783),(15,19*991),(21,1783*991),(26,33572107)}:Finset (ℕ×ℕ)) →
    ((∀p∈V,4111≤p) ∧ (∀p∈V,p<16383 → p∈([4111,7927,8191,8221,16381]:List ℕ))) →
    (7927∈V → (∃!r,r∈V ∧ 7927∣r+1 ∧ ((r=19278463 ∧ ¬19∣w.2) ∨ (r=129860113 ∧ 8191∈V) ∨ 129860113<r)) ∧ ∃p∈V,129860113≤p) →
    (2^a+1)*2^(w.1+k B)*M (U\F)=2^(a-d)*257^(j-t 4111 B)*(w.2/991^t 7927 B)*P B*P (U\F) →
    (257^e+1)*2^(26-w.1+k C)*M (V\F)=2^(d+1)*257^(e-j-t 4111 C)*((33572107/w.2)/991^t 7927 C)*P C*P (V\F) →
    j=1+t 4111 B+∑p∈U\F,f p 257 → E → n≤c

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1.H4 := by
  intro bridge count V
  obtain ⟨H,c,bounded⟩ := count V
  obtain ⟨A,control⟩ := bridge V H c
  refine ⟨A,?_⟩
  intro a U
  dsimp only
  intro j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row floor special bin odd ledger
  have facts := control a U j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row floor special bin odd ledger
  exact facts.2.2 (bounded a U j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row floor special bin odd ledger facts.2.1)

/-- With the structural estimate, the count bound is equivalent to the original fixed-companion problem. -/
theorem count_iff_bound (bridge : H1) : H2 ↔ OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1.H4 := by
  refine ⟨main bridge,?_⟩
  intro bounded V
  obtain ⟨A,cap⟩ := bounded V
  obtain ⟨_,rate⟩ := bridge V 16383 0
  refine ⟨16383,A/5,?_⟩
  intro a U
  dsimp only
  intro j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row floor special bin odd ledger _
  have estimate := (rate a U j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row floor special bin odd ledger).1
  have limited := cap a U j0 phase exp size ep em je dis n607 n991 n1783 h4111 other primes row floor special bin odd ledger
  exact (Nat.le_div_iff_mul_le (by decide : 0<5)).mpr (by simpa only [Nat.mul_comm] using estimate.trans limited)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1_H1_R1_H2_R2_H4_R1_H4_R1
