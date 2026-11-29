import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1

/-!
For the fixed odd part 3^7 times 139^2, isolate an arithmetic question about the
residual primes 7 and 11. Removing them cancels a further factor of 3 and five
factors of 2. The remaining support must contain a prime whose successor is
divisible by 7. It must also supply 11 unless the binary component supplies 11.

The eight-prime normalization used here was proved in the imported R8 work of
jakubkrcmar and collaborators. Titan-MP's height-four exclusion is incorporated
by the parent reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1_H2_R1

/-- A lower bound on the abundance of the residual support forces two primes. -/
def H1 : Prop :=
  ∀ (a : ℕ) (P : Finset ℕ), 20 ≤ a →
    (∀ p ∈ P, p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p) →
    7 ∈ P ∧ 11 ∈ P

/-- Bound the exponents in the remaining equation with the two required supplies. -/
def H2 : Prop :=
  {a : ℕ | a % 32 ≠ 16 ∧ a % 6 ≠ 3 ∧ 20 ≤ a ∧ ∃ R : Finset ℕ,
    4 ≤ R.card ∧
    (∀ r ∈ R, r.Prime ∧ r ∉ ({2,3,5,7,11,19,23,137,139,151,547,4831,9661} : Finset ℕ)) ∧
    (2^a+1)*2^26*(∏ r ∈ R,(r+1)) = 2^(a+1)*(3^3*7*11*139^2)*(∏ r ∈ R,r) ∧
    (∃ r ∈ R, 7 ∣ r+1) ∧ (11 ∣ 2^a+1 ∨ ∃ r ∈ R, 11 ∣ r+1)}.Finite

private theorem no_seven (a : ℕ) : ¬ 7 ∣ 2^a+1 := by
  have h := Nat.mod_add_div a 3
  have h3 : (2:ℕ)^3 ≡ 1 [MOD 7] := by decide
  have hp : (2:ℕ)^a ≡ 2^(a%3) [MOD 7] := by
    conv_lhs => rw [←h, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (2^(a%3))).mul (h3.pow (a/3))
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  have he : (2^a+1)%7 = (2^(a%3)+1)%7 := hp.add (Nat.ModEq.refl 1)
  have small := Nat.mod_lt a (by decide : 0 < 3)
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h0|h0|h0 <;>
    rw [hz,h0] at he <;> norm_num at he

private theorem supplier {p a : ℕ} {R : Finset ℕ} (hp : p.Prime) (hne : p ≠ 2)
    (h : p ∣ (2^a+1)*2^26*(∏ r ∈ R,(r+1))) :
    p ∣ 2^a+1 ∨ ∃ r ∈ R, p ∣ r+1 := by
  rcases hp.dvd_mul.mp h with left | right
  · rcases hp.dvd_mul.mp left with hseed | htwo
    · exact Or.inl hseed
    · exact False.elim (hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow htwo)))
  · exact Or.inr ((hp.prime.dvd_finsetProd_iff (fun r : ℕ => r+1)).mp right)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1.H2 := by
  intro force remaining
  apply remaining.subset
  rintro a ⟨res32,res6,ha,S,hcard,_,hS,E⟩
  obtain ⟨prime,avoid,bal⟩ := Core42255027.balance_of_test (by omega : 0<a) hS E
  let F : Finset ℕ := {5,19,23,137,151,547,4831,9661}
  let P := S \ F
  obtain ⟨sub,_,pr,eqn,_,_⟩ := Core3139Seed.residual (by omega : 0<a)
    (fun p hp => ⟨(prime p hp).1,(prime p hp).2,
      fun h => avoid p hp (by simp [h]),fun h => avoid p hp (by simp [h])⟩) bal
  have ok (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ p ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    obtain ⟨pp,h2,h3,h139,out⟩ := pr p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at out ⊢
    tauto
  obtain ⟨seven,eleven⟩ := force a P ha ok eqn
  let C : Finset ℕ := {7,11}
  let R := P \ C
  have hC : C ⊆ P := by
    intro x hx
    rcases (show x=7 ∨ x=11 by simpa [C] using hx) with rfl|rfl
    · exact seven
    · exact eleven
  have pcard : P.card = S.card - 8 := by
    rw [show P=S\F from rfl, Finset.card_sdiff_of_subset sub]
    rfl
  have rcard : R.card = P.card - 2 := by
    rw [show R=P\C from rfl, Finset.card_sdiff_of_subset hC]
    rfl
  have outside (r : ℕ) (hr : r ∈ R) :
      r.Prime ∧ r ∉ ({2,3,5,7,11,19,23,137,139,151,547,4831,9661} : Finset ℕ) := by
    obtain ⟨hin,hout⟩ := Finset.mem_sdiff.mp hr
    obtain ⟨pp,rest⟩ := ok r hin
    simp only [C,Finset.mem_insert,Finset.mem_singleton] at hout rest ⊢
    tauto
  have splitP (g : ℕ → ℕ) : (∏ p ∈ P,g p) = (∏ p ∈ R,g p)*(g 7*g 11) := by
    rw [← Finset.prod_sdiff hC (f:=g)]
    simp [R,C]
  change (2^a+1)*2^21*(∏ p ∈ P,(p+1)) = 2^(a+1)*1565001*(∏ p ∈ P,p) at eqn
  rw [splitP (fun p => p+1), splitP (fun p => p)] at eqn
  have normalized : (2^a+1)*2^26*(∏ r ∈ R,(r+1)) =
      2^(a+1)*(3^3*7*11*139^2)*(∏ r ∈ R,r) := by
    change (2^a+1)*2^21*((∏ r ∈ R,(r+1))*(8*12)) =
      2^(a+1)*1565001*((∏ r ∈ R,r)*(7*11)) at eqn
    linarith only [eqn]
  have witness (p : ℕ) (pp : p.Prime) (p2 : p ≠ 2) (d : p ∣ 3^3*7*11*139^2) :
      p ∣ 2^a+1 ∨ ∃ r ∈ R, p ∣ r+1 := by
    apply supplier pp p2
    rw [normalized]
    exact (d.mul_left _).mul_right _
  exact ⟨res32,res6,ha,R,by omega,outside,normalized,
    (witness 7 (by decide) (by decide) (by decide)).resolve_left (no_seven a),
    witness 11 (by decide) (by decide) (by decide)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1_H2_R1
