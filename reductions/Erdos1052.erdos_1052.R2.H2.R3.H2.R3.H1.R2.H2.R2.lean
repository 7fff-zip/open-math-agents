import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R2.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R2.H2
-- Credit: @usjpin
-- uses note #279488

/-!
# High-jump heads: the Mersenne budget and the pure parents

Write d q for the odd part of 1+q. A counted head q has d q in S, 32 dividing 1+q, and no
high-jump parent. The odd part of the balance reads X * prod d = c * prod S, where X is the
odd part of sigma*(2^a c). Every prime of S that is not d p for some p in S must therefore
divide X or a composite shift d p not in S. Comparing the numbers of prime factors on the two
sides gives at most Omega(c) + #{p : d p not in S} such primes. The merged estimate
nonordinary_demands bounds the second term by 2 Omega(c) + 2 N1, where N1 counts the Mersenne
primes of S (d q = 1). Heads with a pure parent (d p = q, necessarily a short jump; by note
#279488 1+p is 2q or 8q, apart from at most one head with d q = 3) are counted by H2.
H1 is the Mersenne bound, and each H is strictly weaker than the parent target. H2 counts a subset of
the heads. H1 has the same statement as the open leaf Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R2.H2.R1.H1
(the core of R2.H2.R3.H1), so a proof of one closes both.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2_H2_R2

/-- Uniform bound on the number of simple Mersenne primes of a completion. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1 + q) = 1)).card ≤ K

/-- Uniform bound on the high-jump heads that have a pure parent d p = q in S. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        ∃ p ∈ S, ordCompl[2] (1 + p) = q)).card ≤ K

open ArithmeticFunction


theorem omega_prod (s : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ q ∈ s, d q ≠ 0) :
    cardFactors (∏ q ∈ s, d q) = ∑ q ∈ s, cardFactors (d q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, cardFactors_mul (hd q (by simp))
      (Finset.prod_ne_zero_iff.mpr fun r hr => hd r (by simp [hr])), ih (fun r hr => hd r (by simp [hr]))]

theorem omega_mono {x y : ℕ} (hy : y ≠ 0) (hd : x ∣ y) :
    cardFactors x ≤ cardFactors y := by
  obtain ⟨z,rfl⟩ := hd
  rw [cardFactors_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  omega

/-- The S-primes with no shifted parent d p = q are paid for by the prime budget of the
odd balance: at most Omega(c) plus the number of composite shifts. -/
theorem unparented_le {S : Finset ℕ} {c X : ℕ} (d : ℕ → ℕ)
    (hp : ∀ q ∈ S, q.Prime) (hc : c ≠ 0) (hX : X ≠ 0)
    (hd : ∀ q ∈ S, d q ≠ 0)
    (bal : X * ∏ p ∈ S, d p = c * ∏ p ∈ S, p) :
    (S.filter (fun q => ¬ ∃ p ∈ S, d p = q)).card ≤
      cardFactors c + (S.filter (fun p => d p ∉ S)).card := by
  classical
  set T := S.filter (fun q => ¬ ∃ p ∈ S, d p = q) with hT
  set In := S.filter (fun p => d p ∈ S) with hIn
  set Out := S.filter (fun p => d p ∉ S) with hOut
  have hsplit : (∏ p ∈ S, d p) = (∏ p ∈ In, d p) * ∏ p ∈ Out, d p :=
    (Finset.prod_filter_mul_prod_filter_not S (fun p => d p ∈ S) d).symm
  have hInz : (∏ p ∈ In, d p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp' => hd p (Finset.mem_filter.mp hp').1)
  have hOutz : (∏ p ∈ Out, d p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp' => hd p (Finset.mem_filter.mp hp').1)
  have hSz : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp' => (hp p hp').ne_zero)
  -- every unparented prime divides X * ∏_{Out} d
  have hdiv : (∏ q ∈ T, q) ∣ X * ∏ p ∈ Out, d p := by
    apply Finset.prod_primes_dvd
    · intro q hq
      exact (hp q (Finset.mem_filter.mp hq).1).prime
    · intro q hq
      obtain ⟨hqS, hno⟩ := Finset.mem_filter.mp hq
      have hq1 : q ∣ c * ∏ p ∈ S, p := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) c
      rw [← bal, hsplit, ← mul_assoc, mul_comm X, mul_assoc] at hq1
      rcases (hp q hqS).prime.dvd_or_dvd hq1 with hA | hB
      · exfalso
        obtain ⟨p, hpIn, hqp⟩ := (Prime.dvd_finsetProd_iff (hp q hqS).prime _).mp hA
        obtain ⟨hpS, hdpS⟩ := Finset.mem_filter.mp hpIn
        have heq : q = d p := (Nat.prime_dvd_prime_iff_eq (hp q hqS) (hp _ hdpS)).mp hqp
        exact hno ⟨p, hpS, heq.symm⟩
      · exact hB
  have hTcard : cardFactors (∏ q ∈ T, q) = T.card := by
    rw [omega_prod T (fun q => q) (fun q hq => (hp q (Finset.mem_filter.mp hq).1).ne_zero)]
    rw [Finset.sum_congr rfl (fun q hq => cardFactors_apply_prime (hp q (Finset.mem_filter.mp hq).1)),
      Finset.sum_const, smul_eq_mul, mul_one]
  have hle := omega_mono (mul_ne_zero hX hOutz) hdiv
  rw [hTcard, cardFactors_mul hX hOutz,
    omega_prod Out d (fun p hp' => hd p (Finset.mem_filter.mp hp').1)] at hle
  -- the full budget
  have hfull := congrArg cardFactors bal
  rw [cardFactors_mul hX (Finset.prod_ne_zero_iff.mpr hd), cardFactors_mul hc hSz,
    omega_prod S d hd, omega_prod S (fun p => p) (fun p hp' => (hp p hp').ne_zero)] at hfull
  have hones : ∑ p ∈ S, cardFactors p = S.card := by
    rw [Finset.sum_congr rfl (fun p hp' => cardFactors_apply_prime (hp p hp')),
      Finset.sum_const, smul_eq_mul, mul_one]
  rw [hones] at hfull
  have hsumsplit : ∑ p ∈ S, cardFactors (d p) =
      (∑ p ∈ In, cardFactors (d p)) + ∑ p ∈ Out, cardFactors (d p) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => d p ∈ S) (fun p => cardFactors (d p))).symm
  have hInsum : ∑ p ∈ In, cardFactors (d p) = In.card := by
    rw [Finset.sum_congr rfl (fun p hp' => cardFactors_apply_prime (hp _ (Finset.mem_filter.mp hp').2)),
      Finset.sum_const, smul_eq_mul, mul_one]
  have hcard : In.card + Out.card = S.card :=
    Finset.card_filter_add_card_filter_not _
  omega


/-- The odd part of a finite product is the product of the odd parts. -/
theorem ordCompl_prod (S : Finset ℕ) (f : ℕ → ℕ) :
    ordCompl[2] (∏ p ∈ S, f p) = ∏ p ∈ S, ordCompl[2] (f p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q S hq ih => rw [Finset.prod_insert hq, Finset.prod_insert hq, Nat.ordCompl_mul, ih]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨K1, hK1⟩ := h1 c hc hpow
  obtain ⟨K2, hK2⟩ := h2 c hc hpow
  refine ⟨3 * cardFactors c + 2 * K1 + K2, ?_⟩
  intro a S
  dsimp only
  intro ha hS4 hSsub hpS hbal
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hp : ∀ q ∈ S, q.Prime := fun q hq => (hpS q hq).1
  have hp3 : ∀ q ∈ S, 3 ≤ q := fun q hq => (Finset.mem_Icc.mp (hSsub hq)).1
  set d : ℕ → ℕ := fun q => ordCompl[2] (1 + q) with hd_def
  have hd0 : ∀ q ∈ S, d q ≠ 0 := fun q _ => (Nat.ordCompl_pos 2 (by omega)).ne'
  set u := ∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p) with hu_def
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p _ => by positivity)
  have hX0 : ordCompl[2] u ≠ 0 := (Nat.ordCompl_pos 2 hu0).ne'
  have hodd_prod : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h2d
    obtain ⟨p, hpS', h2p⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp h2d
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p hpS')).mp h2p
    have := hp3 p hpS'
    omega
  have hc2 : ¬ 2 ∣ c := by obtain ⟨k, hk⟩ := hc; omega
  -- odd part of the balance
  have hodd : ordCompl[2] u * ∏ p ∈ S, d p = c * ∏ p ∈ S, p := by
    have h := congrArg (fun n => ordCompl[2] n) hbal
    rw [Nat.ordCompl_mul, Nat.ordCompl_mul, ordCompl_prod S (fun p => 1 + p)] at h
    rw [show 2 * (2 ^ a * c) = 2 ^ (a + 1) * c by ring,
      Nat.ordCompl_pow_mul_of_not_dvd (a + 1) Nat.prime_two hc2,
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr hodd_prod)] at h
    exact h
  have hT := unparented_le d hp hc0 hX0 hd0 hodd
  have hbal_dvd : (∏ q ∈ S, d q) ∣ c * ∏ q ∈ S, q := by
    rw [← hodd]; exact dvd_mul_left _ _
  have hnon := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.nonordinary_demands hc0 hp hd0 hbal_dvd
  have hN1 := hK1 a S ha hS4 hSsub hpS hbal
  have hHP := hK2 a S ha hS4 hSsub hpS hbal
  -- every counted head is unparented or has a pure parent
  have hsub : S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        95 ≤ q ∧ q % 3 ≠ 0 ∧ q % 5 ≠ 0 ∧
        (r % 3 = 1 → Odd ((1 + q).factorization 2) ∧ q % 3 = 1)) ⊆
      S.filter (fun q => ¬ ∃ p ∈ S, d p = q) ∪
      S.filter (fun q => ordCompl[2] (1 + q) ∈ S ∧ 32 ∣ 1 + q ∧
        (¬ ∃ q' ∈ S, 32 ∣ 1 + q' ∧ ordCompl[2] (1 + q') = q) ∧
        ∃ p ∈ S, ordCompl[2] (1 + p) = q) := by
    intro q hq
    obtain ⟨hqS, hPq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, h32, hno, -⟩ := hPq
    by_cases hpar : ∃ p ∈ S, d p = q
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, hr, h32, hno, hpar⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqS, hpar⟩)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have hN1' : (S.filter (fun q => d q = 1)).card ≤ K1 := hN1
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R2_H2_R2
