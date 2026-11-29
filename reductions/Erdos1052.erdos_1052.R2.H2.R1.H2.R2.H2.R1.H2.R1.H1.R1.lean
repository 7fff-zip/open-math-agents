import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1

/-!
For a single repeated base z at least 1577 and binary exponent a at least 10,
the completion balance forces 3 and 5 to be simple and 5 to be the only
simple prime congruent to 2 modulo 3. Through one trillion there are just
two possible bases, with prescribed binary valuations and restrictions on
the core exponent. Outside that range the base divides a specified Fermat
number at index at least 20. If e=2 then the binary exponent is a pure power of two and 2a equals the multiplicative order of 2 modulo z. The parent already bounds a<10.

The sparse-core product inequality is due to @adammcarter in R1.H2.R1.
The Fermat sieve and the exceptional cases and the square-core odd-multiplier theorem draw on @ubuwaits's research
notes on Erdős 1052. H1 is accompanied by a standalone Lean proof.
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-- Restrictions from the single-prime balance. -/
def H1 : Prop :=
  ∀ (a z e : ℕ) (S : Finset ℕ), z.Prime → 1577≤z → 2≤e → 10≤a →
    (∀ t∈S,t.Prime ∧ t≠2) → (∀ t∈S,¬t∣2^a*z^e) →
    (2^a+1)*(z^e+1)*∏ t∈S,(t+1)=2^(a+1)*z^e*∏ t∈S,t →
    (3∈S ∧ 5∈S ∧ ∀ t∈S,t%3=2 → t=5) ∧ Even e ∧
    (e=2 → a=2^(a.factorization 2) ∧ 2*a=orderOf (2:ZMod z) ∧ 2*a∣z-1) ∧
    ((z=65537 ∧ a.factorization 2=4 ∧ 16∣e ∧ ∀ j∈[5,6],e.factorization 2≠j) ∨ (z=167772161 ∧ a.factorization 2=23 ∧ 32∣e ∧ ∀ j∈[6,8,10,15],e.factorization 2≠j) ∨ (1000000000000<z ∧ 20≤a.factorization 2 ∧ z%3=2 ∧ z∣2^(2^(a.factorization 2))+1 ∧ 2^(a.factorization 2+1)∣z-1))

/-- Bound the shift valuation for the finitely many small prime bases. -/
def H2 : Prop :=
  ∀ z e : ℕ, z.Prime → 2≤e → let c := z^e
    ∃ V2a : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      10 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        (1 + c).factorization 2 + (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 1 ∧ 2 * p ∣ r + 1) →
        z<1577 → (1 + p).factorization 2 ≤ V2a

/-- Bound the shift valuation for the two exceptional bases. -/
def H3 : Prop :=
  ∀ z e : ℕ, z.Prime → 2≤e → let c := z^e
    ∃ V2a : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      10 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        (1 + c).factorization 2 + (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 1 ∧ 2 * p ∣ r + 1) →
        (3∈S ∧ 5∈S ∧ ∀ t∈S,t%3=2 → t=5) →
        ((z=65537 ∧ a.factorization 2=4 ∧ 16∣e ∧ ∀ j∈[5,6],e.factorization 2≠j) ∨ (z=167772161 ∧ a.factorization 2=23 ∧ 32∣e ∧ ∀ j∈[6,8,10,15],e.factorization 2≠j)) → (1 + p).factorization 2 ≤ V2a

/-- Bound the shift valuation for a base above one trillion in the forced Fermat layer. -/
def H4 : Prop :=
  ∀ z e : ℕ, z.Prime → 2≤e → let c := z^e
    ∃ V2a : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      10 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      S.card + (1 + c).factorization 2 ≤ a + 1 →
      ∀ p ∈ S, p % 4 = 3 →
        2 ≤ (1 + p).factorization 2 →
        (1 + c).factorization 2 + (S.card - 1) + (1 + p).factorization 2 ≤ a + 1 →
        (∃ r ∈ S, p < r ∧ r % 4 = 1 ∧ 2 * p ∣ r + 1) →
        (3∈S ∧ 5∈S ∧ ∀ t∈S,t%3=2 → t=5) →
        4≤e → Even e → (1000000000000<z ∧ 20≤a.factorization 2 ∧ z%3=2 ∧ z∣2^(2^(a.factorization 2))+1 ∧ 2^(a.factorization 2+1)∣z-1) → (1 + p).factorization 2 ≤ V2a

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro structureBound small exceptional large c odd powerful card _ minc
  obtain ⟨z,support⟩ := Finset.card_eq_one.mp card
  have zm : z∈c.primeFactors := by simp [support]
  have zp := Nat.prime_of_mem_primeFactors zm
  let e := c.factorization z
  have ep : 2≤e := powerful z zm
  have form : c=z^e := by
    have fac := Nat.prod_factorization_pow_eq_self (by omega : c≠0)
    dsimp only [Finsupp.prod] at fac
    rw [Nat.support_factorization,support,Finset.prod_singleton] at fac
    exact fac.symm
  obtain ⟨A,ab⟩ := small z e zp ep
  obtain ⟨B,bb⟩ := exceptional z e zp ep
  obtain ⟨C,cb⟩ := large z e zp ep
  refine ⟨max (max 10 (max A (max B C))) z,?_⟩
  intro a S
  dsimp only
  intro ha size subset primes balance budget p ps res valuation top link
  have lift : (1+p).factorization 2 ≤ max 10 (max A (max B C)) → (1+p).factorization 2 ≤ max (max 10 (max A (max B C))) z := fun le => le.trans (le_max_left _ _)
  by_cases age : 10≤a
  · have argsA := ab a S
    have argsB := bb a S
    have argsC := cb a S
    dsimp only at argsA argsB argsC
    rw [←form] at argsA argsB argsC
    specialize argsA age size subset primes balance budget p ps res valuation top link
    specialize argsB age size subset primes balance budget p ps res valuation top link
    specialize argsC age size subset primes balance budget p ps res valuation top link
    by_cases threshold : z<1577
    · exact lift <| (argsA threshold).trans ((le_max_left _ _).trans (le_max_right _ _))
    have simple : ∀ t∈S,t.Prime ∧ t≠2 := by
      intro t ts
      have rng := (Finset.mem_Icc.mp (subset ts)).1
      exact ⟨(primes t ts).1,by omega⟩
    have prod := OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1.u_eq_mul_of_single_pow odd card ha
    dsimp only at prod
    rw [prod] at balance
    have eq : (2^a+1)*(z^e+1)*∏ t∈S,(t+1)=2^(a+1)*z^e*∏ t∈S,t := by
      simpa only [←form,Nat.add_comm 1,pow_succ',Nat.mul_assoc] using balance
    have outside : ∀ t∈S,¬t∣2^a*z^e := by
      rw [←form]
      exact fun t ts => (primes t ts).2
    obtain ⟨simp35,ee,square,alternatives⟩ := structureBound a z e S zp (by omega) ep age simple outside eq
    by_cases es : e=2
    · have sep := (square es).2.2
      have pos := zp.two_le
      have lim := Nat.le_of_dvd (by omega : 0<z-1) sep
      exact (show (1+p).factorization 2≤z by omega).trans (le_max_right _ _)
    have four : 4≤e := by obtain ⟨i,ii⟩ := ee; omega
    rcases alternatives with left|middle|high
    · exact lift <| (argsB simp35 (Or.inl left)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact lift <| (argsB simp35 (Or.inr middle)).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    · exact lift <| (argsC simp35 four ee high).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact lift <| (show (1+p).factorization 2≤10 by omega).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1
