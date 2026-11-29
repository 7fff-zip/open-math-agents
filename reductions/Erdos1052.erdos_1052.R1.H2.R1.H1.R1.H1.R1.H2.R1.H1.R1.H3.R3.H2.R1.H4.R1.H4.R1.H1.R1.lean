import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1

/-! Separate the prime index, the distribution of factors of three, the
first three ordinary primes, and the unique supplier of their member 127. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1
open Finset

/-- The quotient of the binary exponent by eight is prime. -/
def H1 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), a%16=8 → 262≤a →
    (∀r∈R,r.Prime ∧ r≠2 ∧ r≠3) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) → (a/8).Prime

/-- The four factors of three in the ordinary successors occur singly, with
at most one successor receiving two of them. -/
def H2 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑ r ∈ R,(r+1).factorization 3)+(47+1 : ℕ).factorization 3=5 →
    (∀ r ∈ R, ¬27∣r+1) ∧ (R.filter (fun r => 9∣r+1)).card≤1

/-- In either admissible distribution, 127 is the third ordinary prime. -/
def H3 : Prop :=
  ∀ (a : ℕ) (R : Finset ℕ), 262 ≤ a →
    (∀ r ∈ R, 47 < r ∧ r.Prime ∧ r ≠ 2 ∧
      r ∉ ({3,5,7,11,17,19,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    (∀ r ∈ R, ¬5∣r+1 ∧ ¬19∣r+1 ∧ ¬257∣r+1) →
    (∑ r ∈ R,(r+1).factorization 3)+(47+1 : ℕ).factorization 3=5 →
    ((∀ r ∈ R, ¬27∣r+1) ∧ (R.filter (fun r => 9∣r+1)).card≤1) →
    ∃i j : ℕ, (i,j)∈({(61,71),(61,73),(71,73)} : Finset (ℕ×ℕ)) ∧ R.filter (·≤127)=({i,j,127}:Finset ℕ)

/-- The three ordinary primes determine the catalogue of suppliers of 127. -/
def H4 : Prop :=
  ∀ (a i j : ℕ) (R : Finset ℕ),
    (∀ r ∈ R, 47<r ∧ r.Prime) →
    (2^a+1)*2^27*(47+1)*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^5*257*37*31*47)*(∏ r ∈ R,r) →
    ((∀ r ∈ R, ¬27∣r+1) ∧ (R.filter (fun r => 9∣r+1)).card≤1) →
    (i,j)∈({(61,71),(61,73),(71,73)} : Finset (ℕ×ℕ)) →
    R.filter (·≤127)=({i,j,127}:Finset ℕ) →
    ∃q ∈ R, 127<q ∧ 127∣q+1 ∧
      (∀r∈R,127<r → 127∣r+1 → r=q) ∧
      (30000≤q ∨ q∈(if i=71 then {761,1523,7873,18541} else if j=71 then
        {761,1523,9397,15493} else {761,1523,15493,18287,18541}:Finset ℕ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1.H1 := by
  intro index profile front supplier a p R pp pfloor phase _order h8 ha _sieve pr bal unused cost
  have prime := index a R h8 ha (fun r hr =>
    ⟨(pr r hr).2.1,(pr r hr).2.2.1,by have := (pr r hr).1; omega⟩) bal
  have power : a=8*p := by
    rcases phase with h|⟨sq,_⟩
    · exact h
    · have ap : a/8=p^2 := by simp [sq]
      rw [ap] at prime
      have divides : p∣p^2 := by simp [pow_two]
      have grow := Nat.mul_le_mul_left p (show 2≤p by omega)
      rcases (Nat.dvd_prime prime).mp divides with h|h <;> simp only [pow_two] at * <;> omega
  have charges := profile a R ha pr bal unused cost
  obtain ⟨i,j,hit,hR⟩ := front a R ha pr bal unused cost charges
  exact ⟨power,i,j,hit,hR,supplier a i j R (fun r hr => ⟨(pr r hr).1,(pr r hr).2.1⟩)
    bal charges hit hR⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H1_R1
