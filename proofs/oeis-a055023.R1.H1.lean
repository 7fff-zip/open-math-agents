import OMAReductions.R_oeis_a055023_R1

/-- In `ZMod p`, a sum over `p * q` consecutive naturals of a power is `q` times the sum over one period. -/
lemma sum_range_mul_pow_zmod (p q e : ℕ) :
    (∑ m ∈ Finset.range (p * q), ((m : ZMod p) ^ e)) =
      (q : ZMod p) * ∑ r ∈ Finset.range p, ((r : ZMod p) ^ e) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∀ x ∈ Finset.range p, (((p * q + x : ℕ) : ZMod p) ^ e) = ((x : ZMod p) ^ e) := by
      intro x _
      push_cast
      simp
    rw [Finset.sum_congr rfl this]
    push_cast
    ring

/-- A Giuga number is squarefree: if `p ^ 2 ∣ n` then `n ∤ ∑_{m < n} m ^ (n - 1) + 1`. -/
theorem giuga_squarefree : ∀ n : ℕ, 1 < n → ¬ Squarefree n →
    ¬ n ∣ (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) + 1 := by
  intro n hn hsq hdvd
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, c, hc⟩ := hsq
  have := Fact.mk hp
  have hIcc : Finset.Icc 1 (n - 1) = Finset.Ico 1 n := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have hsum : (∑ m ∈ Finset.Icc 1 (n - 1), m ^ (n - 1)) = ∑ m ∈ Finset.range n, m ^ (n - 1) := by
    rw [hIcc, Finset.sum_range_eq_add_Ico _ (by omega), zero_pow (by omega), zero_add]
  rw [hsum] at hdvd
  have hpd : (p : ℕ) ∣ (∑ m ∈ Finset.range n, m ^ (n - 1)) + 1 :=
    (show p ∣ n from ⟨p * c, by rw [hc]; ring⟩).trans hdvd
  have h0 : (((∑ m ∈ Finset.range n, m ^ (n - 1)) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 hpd
  have hn : n = p * (p * c) := by rw [hc]; ring
  push_cast at h0
  rw [hn, sum_range_mul_pow_zmod] at h0
  have hq : ((p * c : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]; exact Dvd.intro c rfl
  rw [hq, zero_mul, zero_add] at h0
  exact one_ne_zero h0

theorem OMA.solution : OMA.R_oeis_a055023_R1.H1 := giuga_squarefree
