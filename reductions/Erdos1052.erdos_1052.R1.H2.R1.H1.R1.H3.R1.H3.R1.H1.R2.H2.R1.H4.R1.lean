import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R1.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R1.H4
-- Credit: @Nutcasey

/-!
# Separate the binary and odd-component supply of seventeen

For `a = 4` modulo eight, the period of powers modulo 289 shows that
`17^2` divides `2^a + 1` exactly when `17` divides `a`. In this case the
factor 354689 is forced, and if `17^2` divides `a`, so is 295937.
Both are 8 modulo 9 and must be repeated primes. In the other case a
supplier must have exponent outside the multiples of 16, by Fermat's
little theorem modulo 17.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1_H4_R1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem binary_square {a : ℕ} (ha : a % 8 = 4) :
    17^2 ∣ 2^a + 1 ↔ 17 ∣ a := by
  have table : ∀ r : Fin 136, ((2^r.val+1)%289=0 ↔ r.val=68) := by decide +kernel
  have period : (2:ℕ)^136 ≡ 1 [MOD 289] := by decide +kernel
  have power : (2:ℕ)^a ≡ 2^(a%136) [MOD 289] := by
    conv_lhs => rw [← Nat.mod_add_div a 136, pow_add, pow_mul]
    simpa only [one_pow,mul_one] using
      (Nat.ModEq.refl (2^(a%136))).mul (period.pow (a/136))
  have sum := power.add_right 1
  change (2^a+1)%289 = (2^(a%136)+1)%289 at sum
  change 289 ∣ 2^a+1 ↔ 17 ∣ a
  have residue : (2^(a%136)+1)%289=0 ↔ a%136=68 :=
    table ⟨a%136,Nat.mod_lt _ (by decide)⟩
  constructor
  · intro h
    have hsmall := residue.mp (sum.symm.trans (Nat.mod_eq_zero_of_dvd h))
    exact ⟨4+8*(a/136), by omega⟩
  · rintro ⟨u, rfl⟩
    have hu : u%8=4 := by omega
    have hm := Nat.mod_add_div u 8
    rw [hu] at hm
    have hr : (17*u)%136=68 := by omega
    exact Nat.dvd_of_mod_eq_zero (sum.trans (residue.mpr hr))

set_option maxRecDepth 10000 in
private theorem not_donor {p e : ℕ} (he : 16 ∣ e) : ¬ 17 ∣ 1+p^e := by
  obtain ⟨j,rfl⟩ := he
  have residues : ∀ r : Fin 17, r.val^16%17=0 ∨ r.val^16%17=1 := by decide +kernel
  have reduced := (Nat.mod_modEq p 17).symm.pow 16
  change p^16%17 = (p%17)^16%17 at reduced
  have bounds : p^16%17=0 ∨ p^16%17=1 := by
    rw [reduced]
    exact residues ⟨p%17,Nat.mod_lt _ (by decide)⟩
  intro hd
  have remainder := Nat.mod_eq_zero_of_dvd hd
  rw [pow_mul, Nat.add_mod, Nat.pow_mod] at remainder
  rcases bounds with h | h
  · by_cases hj : j=0
    · simp [hj] at remainder
    · simp [h,zero_pow hj] at remainder
  · simp [h] at remainder

private theorem dichotomy {a : ℕ} {P : Finset ℕ} {e : ℕ → ℕ}
    (ha : a % 8 = 4)
    (sources : 17^2 ∣ 2^a+1 ∨ ∃ p ∈ P, p ≠ 2 ∧ p ≠ 17 ∧ 17 ∣ 1+p^e p) :
    17 ∣ a ∨ ∃ p ∈ P, p ≠ 2 ∧ p ≠ 17 ∧ ¬ 16 ∣ e p := by
  rcases sources with binary | ⟨p,hp,hp2,hp17,hd⟩
  · exact Or.inl ((binary_square ha).mp binary)
  · exact Or.inr ⟨p,hp,hp2,hp17,fun h => not_donor h hd⟩

private theorem odd_multiple_seed {a d q : ℕ} (ha : a % 8 = 4) (odd : Odd d)
    (hd : d ∣ a) (seed : q ∣ 2^(4*d)+1) : q ∣ 2^a+1 := by
  obtain ⟨k,hk⟩ : ∃ k, a = 4*(2*k+1) := ⟨a/8, by omega⟩
  have coprime : d.Coprime 4 := (Nat.coprime_two_left.mpr odd).symm.pow_right 2
  obtain ⟨t,ht⟩ := coprime.dvd_of_dvd_mul_left (hk ▸ hd)
  have ot : Odd t := (Nat.odd_mul.mp (ht ▸ (show Odd (2*k+1) from ⟨k,rfl⟩))).2
  have mul : a = (4*d)*t := by rw [hk,ht,Nat.mul_assoc]
  rw [mul,pow_mul]
  exact seed.trans (by simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow (2^(4*d)) 1)


def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (11 ∣ padicValNat 2 n → (353 = q ∨ 353 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 353 ∈ S)) ∧
      (n.factorization 17 % 32 = 16 → 257 = q ∨ 257 ∈ S) ∧
      (n.factorization 17 % 32 = 16 → n.primeFactors.card % 2 = 0 → 257 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S → Even (n.factorization 17) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    16 ∣ n.factorization 17 →
    17 ∣ padicValNat 2 n → 354689 ∈ S →
    (17^2 ∣ padicValNat 2 n → 295937 ∈ S) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q ∣ 2 ^ padicValNat 2 n + 1 → ¬ q ∣ padicValNat 2 n) ∧
      (11 ∣ padicValNat 2 n → (353 = q ∨ 353 ∈ S) ∧ (n.primeFactors.card % 2 = 1 → 353 ∈ S)) ∧
      (n.factorization 17 % 32 = 16 → 257 = q ∨ 257 ∈ S) ∧
      (n.factorization 17 % 32 = 16 → n.primeFactors.card % 2 = 0 → 257 ∈ S)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ r : ℕ, r.Prime → (r % 8 = 3 ∨ r % 8 = 5) →
      (padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∣ n) ∧
      (padicValNat 2 n % (r * (r - 1)) = r * ((r - 1) / 2) → r ∈ S)) →
    (∀ r : ℕ, r.Prime → (r % 72 = 35 ∨ r % 72 = 53) →
      padicValNat 2 n % (r - 1) = (r - 1) / 2 → r ∈ S) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S → Even (n.factorization 17) →
    (3 ∣ padicValNat 2 n → 241 ∣ n ∧ (241 ∈ S ∨ 11 ∈ S)) →
    16 ∣ n.factorization 17 →
    ¬ 17 ∣ padicValNat 2 n →
    (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 17 ∧ ¬ 16 ∣ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1.H4 := by
  intro ⟨A,bound_binary⟩ ⟨B,bound_external⟩
  refine ⟨max A B, ?_⟩
  intro n hn S hS hcard hlarge h3 heven unique suppliers hr8 hr72 ha h17 h17even h241 h16
  by_cases binary : 17 ∣ padicValNat 2 n
  · have repeated {r : ℕ} (rp : r.Prime) (r9 : r%9=8)
        (dvd : r ∣ 2^padicValNat 2 n+1) : r ∈ S := by
      obtain ⟨q,_,_,q9,_,_,_,seed,_⟩ := unique
      rcases seed r rp (by omega) dvd with eq | member
      · exact False.elim (q9 (eq ▸ r9))
      · exact member
    have first := repeated (r := 354689) (by norm_num) (by decide)
      (odd_multiple_seed ha (by decide) binary (by decide +kernel))
    have second : 17^2 ∣ padicValNat 2 n → 295937 ∈ S := by
      intro div
      exact repeated (by norm_num) (by decide)
        (odd_multiple_seed ha (by decide) div (by decide +kernel))
    exact (bound_binary n hn S hS hcard hlarge h3 heven unique suppliers hr8 hr72
      ha h17 h17even h241 h16 binary first second).trans (le_max_left A B)
  · have donor := (dichotomy ha (suppliers 17 h17)).resolve_left binary
    exact (bound_external n hn S hS hcard hlarge h3 heven unique suppliers hr8 hr72
      ha h17 h17even h241 h16 binary donor).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R1_H4_R1
