import OMAReductions.R_Erdos1052_erdos_1052_R3

-- Reduction of @Salofe's uniform binary-exponent problem.
-- The reciprocal bound uses @adammcarter's balance and increasing-path estimates.
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R5

/-- The exceptional odd prime divisors have uniformly positive reciprocal sum. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ padicValNat 2 n →
    1/25 < ∑ p ∈ ((n.primeFactors.erase 2).erase 3).filter
      (fun p ↦ 2 ≤ n.factorization p ∨ p % 3 = 2), (p : ℝ)⁻¹

/-- Bound the binary exponent when one fixed exceptional odd prime is present. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    p ∈ n.primeFactors → (2 ≤ n.factorization p ∨ p % 3 = 2) → padicValNat 2 n ≤ A

/-- The contribution from sufficiently large exceptional primes is uniformly small. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 7 ≤ padicValNat 2 n →
    ∑ p ∈ (((n.primeFactors.erase 2).erase 3).filter
      (fun p ↦ 2 ≤ n.factorization p ∨ p % 3 = 2)).filter
      (fun p ↦ B < p), (p : ℝ)⁻¹ ≤ 1/25

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3.H2 := by
  classical
  intro mass localBound tailBound
  obtain ⟨B,tail⟩ := tailBound
  have each (p : ℕ) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      p.Prime → 5 ≤ p → p ∈ n.primeFactors → (2 ≤ n.factorization p ∨ p%3=2) →
      padicValNat 2 n ≤ A := by
    by_cases hp : p.Prime ∧ 5≤p
    · obtain ⟨A,ua⟩ := localBound p hp.1 hp.2
      exact ⟨A,fun n hn _ _ ↦ ua n hn⟩
    · exact ⟨0,fun _ _ pr le ↦ (hp ⟨pr,le⟩).elim⟩
  choose A ub using each
  refine ⟨6+∑ p ∈ Finset.range (B+1), A p,fun n h ↦ ?_⟩
  by_cases ha : 7 ≤ padicValNat 2 n
  · let E := ((n.primeFactors.erase 2).erase 3).filter (fun p ↦ 2 ≤ n.factorization p ∨ p%3=2)
    have nonempty : ∃ p∈E, p≤B := by
      by_contra! no
      have eq : E.filter (fun p ↦ B<p) = E := Finset.filter_true_of_mem no
      have low := mass n h ha
      have high := tail n h ha
      change 1/25 < ∑ p ∈ E, (p:ℝ)⁻¹ at low
      change ∑ p ∈ E.filter (fun p ↦ B<p), (p:ℝ)⁻¹ ≤ 1/25 at high
      exact (not_lt_of_ge (eq ▸ high)) low
    obtain ⟨p,hp,pB⟩ := nonempty
    obtain ⟨mem,prop⟩ := Finset.mem_filter.mp hp
    obtain ⟨ne3,in2⟩ := Finset.mem_erase.mp mem
    obtain ⟨ne2,pf⟩ := Finset.mem_erase.mp in2
    have pr := Nat.prime_of_mem_primeFactors pf
    have big : 5 ≤ p := by
      by_contra! small
      interval_cases p <;> norm_num at *
    have ua := ub p n h pr big pf prop
    have incl := Finset.single_le_sum (f:=A) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega : p<B+1))
    omega
  · omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R5
