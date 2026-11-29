import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R3_H3_R2.H2 := by
  intro n _
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro _ hrat
  set PR : ℚ := ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)
  set PS : ℚ := ∏ p ∈ S, (1 + (p : ℚ)⁻¹)
  have h2pos : (0 : ℚ) < ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  have hPR1 : (1 : ℚ) ≤ PR :=
    Finset.one_le_prod fun q _ => by
      have : (0 : ℚ) ≤ ((q : ℚ) ^ n.factorization q)⁻¹ := by positivity
      linarith
  have hPS1 : (1 : ℚ) ≤ PS :=
    Finset.one_le_prod fun p _ => by
      have : (0 : ℚ) ≤ (p : ℚ)⁻¹ := by positivity
      linarith
  have hmul_eq : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) * (PR * PS) = 2 := by
    linarith [mul_assoc ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) PR PS]
  have hPRPS_pos : (0 : ℚ) < PR * PS := by positivity
  have hlt1 : PR * PS < 2 := by nlinarith
  have hlt2 : PS < 2 := by nlinarith
  refine ⟨hlt1, hlt2, ?_⟩
  have hprod_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) :=
    Finset.prod_pos fun p hp => by
      have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      exact_mod_cast hp'.pos
  have hprod_eq : (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) = PS * ∏ p ∈ S, (p : ℚ) := by
    dsimp only [PS]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    push_cast
    field_simp [hp0]
    ring
  have hq : ((∏ p ∈ S, (1 + p) : ℕ) : ℚ) < ((2 * ∏ p ∈ S, p : ℕ) : ℚ) := by
    push_cast
    rw [show (∏ p ∈ S, (1 + (p : ℚ))) = (∏ p ∈ S, ((1 + p : ℕ) : ℚ)) by
      refine Finset.prod_congr rfl fun p _ => by push_cast; rfl]
    rw [hprod_eq]
    nlinarith
  exact_mod_cast hq
