import OMAReductions.R_Erdos13_erdos_13_variants_general_R3

-- Step Erdos13.erdos_13.variants.general.R3.H1: hypothesis H1 of reduction Erdos13.erdos_13.variants.general.R3
-- Credit: @dogaozden

open Finset

/-- With no summands every element divides the empty sum, so the set is empty. -/
lemma OMA.R3H1.arity_zero (A : Finset ℕ)
    (free : ∀ a ∈ A, ∀ (b : Fin 0 → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) :
    A = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro a ha
  exact free a ha (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (by simp)

/-- A divisibility antichain in [1, N] has at most (N + 1) / 2 elements: the odd parts are
distinct, since equal odd parts make the smaller element divide the larger one. -/
lemma OMA.R3H1.arity_one (N : ℕ) (A : Finset ℕ) (sub : A ⊆ Icc 1 N)
    (free : ∀ a ∈ A, ∀ (b : Fin 1 → ℕ), (∀ i, b i ∈ A) → (∀ i, a < b i) → ¬ (a ∣ ∑ i, b i)) :
    A.card ≤ (N + 1) / 2 := by
  have pos : ∀ a ∈ A, a ≠ 0 := fun a ha => by
    have := (mem_Icc.mp (sub ha)).1
    omega
  have odd : ∀ a ∈ A, ordCompl[2] a % 2 = 1 := fun a ha => by
    have h := Nat.coprime_ordCompl Nat.prime_two (pos a ha)
    exact Nat.odd_iff.mp (Nat.coprime_two_left.mp h)
  have le : ∀ a ∈ A, ordCompl[2] a ≤ N := fun a ha =>
    (Nat.ordCompl_le a 2).trans (mem_Icc.mp (sub ha)).2
  have dvd_of : ∀ a ∈ A, ∀ b ∈ A, ordCompl[2] a = ordCompl[2] b →
      a.factorization 2 ≤ b.factorization 2 → a = b := by
    intro a ha b hb hc hk
    have hab : a ∣ b := by
      rw [← Nat.ordProj_mul_ordCompl_eq_self a 2, ← Nat.ordProj_mul_ordCompl_eq_self b 2, hc]
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 hk) _
    by_contra hne
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (pos b hb)) hab
    exact free a ha (fun _ => b) (fun _ => hb) (fun _ => lt_of_le_of_ne hle hne) (by simpa using hab)
  calc A.card ≤ (range ((N + 1) / 2)).card := by
        apply card_le_card_of_injOn (fun a => ordCompl[2] a / 2)
        · intro a ha
          have h1 := odd a ha
          have h2 := le a ha
          simp only [coe_range, Set.mem_Iio]
          omega
        · intro a ha b hb hab
          have h1 := odd a ha
          have h2 := odd b hb
          have hc : ordCompl[2] a = ordCompl[2] b := by
            simp only at hab
            omega
          rcases le_total (a.factorization 2) (b.factorization 2) with hk | hk
          · exact dvd_of a ha b hb hc hk
          · exact (dvd_of b hb a ha hc.symm hk).symm
    _ = (N + 1) / 2 := card_range _

theorem OMA.solution : OMA.R_Erdos13_erdos_13_variants_general_R3.H1 := by
  intro r hr
  refine ⟨1, ?_⟩
  intro N A sub free
  interval_cases r
  · have hA := OMA.R3H1.arity_zero A free
    subst hA
    simp only [card_empty, Nat.cast_zero, CharP.cast_eq_zero, zero_add, div_one]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · have h := OMA.R3H1.arity_one N A sub free
    have h2 : 2 * A.card ≤ N + 1 := by omega
    have h3 : (2 : ℝ) * A.card ≤ N + 1 := by exact_mod_cast h2
    norm_num
    linarith
