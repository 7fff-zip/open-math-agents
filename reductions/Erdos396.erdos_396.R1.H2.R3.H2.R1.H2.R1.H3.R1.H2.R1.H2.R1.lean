import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1

/-!
The possible failures at repeated prime factors in a linear window have small
density. The same holds for all primes up to a fixed positive power of the
interval length. The thresholds here are explicit, so the remaining step
only needs a single interval and tests only simple larger prime divisors.
The local polynomial estimates build on the smooth-window framework of
Balog and Wooley and its project formalization in the earlier reductions.
-/

open Finset
namespace OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- Unconditional simultaneous bound for medium primes and repeated primes. -/
def H1 : Prop := ∀ (k : ℕ), 17≤k → ∀ A s N P : ℕ,
    let L := k+1
    let h := 2^s
    let u := 2*(s+L+6)
    let T := 4*h*L
    (2^u)^((8*(u+1))*(8*(u+1)))*(2^u)≤N → T^(2*(u+1))≤N → 2*A*T^2≤N → P^(2*(u+1))≤N →
    ∃ E : Finset ℕ, h*E.card≤N ∧ ∀ t∈range N, t∉E →
      let X := A*(N+t)
      k+2≤X → L.factorial^2∣X → ∀ i≤k, ∀ p : ℕ, p.Prime → k<p →
      (p≤P ∨ p^2∣(X-1)-i) → p∣(X-1)-i →
      let v := padicValNat p ((X-1)-i)
      let z := ((X-1)-i)/p^v
      v ≤ ((Ico 1 (Nat.log p z+2)).filter fun j => p≤2*(z/p^(j-1)%p)).card+
        (if p≤2*i then 1 else 0)

/-- A family in one sufficiently long interval may discard all primes except
the simple prime factors above P. The candidate count allows for the losses. -/
def H2 : Prop := ∀ (k : ℕ), 17≤k → ∃ (A s N P : ℕ) (F : Finset ℕ),
    let L := k+1
    let h := 2^s
    let u := 2*(s+L+6)
    let T := 4*h*L
    L≤h ∧ (2^s)^((8*(s+1))*(8*(s+1)))*(2^s)≤N ∧
    (2^u)^((8*(u+1))*(8*(u+1)))*(2^u)≤N ∧ T^(2*(u+1))≤N ∧ 2*A*T^2≤N ∧ P^(2*(u+1))≤N ∧
    2*N<h*F.card ∧ ∀ t∈F, t∈range N ∧
      let X := A*(N+t)
      k+2≤X ∧ L.factorial^2∣X ∧ ∀ i≤k, ∀ p : ℕ, p.Prime → k<p →
      P<p → ¬p^2∣(X-1)-i → p∣(X-1)-i →
      let v := padicValNat p ((X-1)-i)
      let z := ((X-1)-i)/p^v
      v ≤ ((Ico 1 (Nat.log p z+2)).filter fun j => p≤2*(z/p^(j-1)%p)).card+
        (if p≤2*i then 1 else 0)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro few select k hk
  obtain ⟨A,s,N,P,F,base,oldSize,len,first,second,cap,many,collection⟩ := select k hk
  obtain ⟨E,small,recover⟩ := few k hk A s N P len first second cap
  have incl : F⊆(F\E)∪E := by
    intro t ht
    by_cases member : t∈E
    · exact mem_union_right _ member
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,member⟩)
  have counts := (card_le_card incl).trans (card_union_le ..)
  have scaled := Nat.mul_le_mul_left (2^s) counts
  have enough : N<2^s*(F\E).card := by
    rw [Nat.mul_add] at scaled
    omega
  refine ⟨A,1,N,N,s,F\E,by decide,one_dvd _,base,oldSize,enough,?_⟩
  intro t ht
  obtain ⟨inside,off⟩ := mem_sdiff.mp ht
  obtain ⟨rangeHit,big,square,high⟩ := collection t inside
  simp only [pow_one]
  refine ⟨rangeHit,big,square,?_⟩
  intro i hi p hp kp _ hit
  by_cases tested : p≤P ∨ p^2∣(A*(N+t)-1)-i
  · exact recover t rangeHit off big square i hi p hp kp tested hit
  · obtain ⟨above,simple⟩ := not_or.mp tested
    exact high i hi p hp kp (by omega) simple hit

end OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
