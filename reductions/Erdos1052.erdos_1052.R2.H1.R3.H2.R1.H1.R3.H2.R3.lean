import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3
import Mathlib

/-!
# Erdős 1052: the simple odd primes have reciprocal sum at most `1` (`R2.H1.R3.H2.R1.H1.R3.H2`)

The step asks for a small reciprocal mass `Σ 1 / (p + 1)` over the simple odd primes `p` of a
unitary perfect number `n` in a window `(A, m]`.

The balance equation `∏_{p ∣ n} (1 + p ^ v_p(n)) = 2 n = 2 ∏_{p ∣ n} p ^ v_p(n)` reads
`∏_{p ∣ n} (1 + p ^ (-v_p(n))) = 2`. Every factor is at least `1`, so the simple odd primes `P` alone
give `∏_{p ∈ P} (1 + 1 / p) ≤ 2`, and since `1 + Σ x_i ≤ ∏ (1 + x_i)` for `x_i ≥ 0`,

  `Σ_{p ∈ P} 1 / p ≤ 1`.

* `H1` (proved here, `h1_holds`): for every unitary perfect `n`, `Σ_{p ∈ P} 1 / p ≤ 1`.
* `H2` (the open core): the window estimate of the step, given this global reciprocal bound on `P`.

So the whole reciprocal mass of `P` is bounded by `1`, independent of `n`, and the step asks for
the part beyond `A` to be uniformly small. Example: for `n = 146361946186458562560000` the simple
odd primes `3, 7, 11, 13, 19, 37, 79, 109, 157, 313` have reciprocal sum about `0.755`.
-/

-- Credit: @t1c1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R3

/-- The simple odd primes of a unitary perfect number have reciprocal sum at most `1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∑ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 / (p : ℚ)) ≤ 1

/-- The open core: the window estimate, given the global reciprocal bound of `H1`. -/
def H2 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ A B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∑ p ∈ P, (1 / (p : ℚ)) ≤ 1 →
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∑ p ∈ P.filter (fun p => A < p ∧ p ≤ m), (1 / ((p : ℚ) + 1)) ≤ 1 / (D : ℚ)

/-- `1 + Σ x_i ≤ ∏ (1 + x_i)` for nonnegative `x_i`. -/
theorem one_add_sum_le_prod (s : Finset ℕ) (x : ℕ → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have ih' := ih hs
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hs
    nlinarith [mul_nonneg hxa hsum, mul_nonneg (by linarith : (0 : ℚ) ≤ 1 + x a)
      (sub_nonneg.mpr ih')]

/-- The integer form: `∏_{p ∈ P} (p + 1) ≤ 2 ∏_{p ∈ P} p`. -/
theorem prod_shift_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (p + 1) ≤
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p := by
  obtain ⟨hpos, hbal⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hbal
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  set pr : ℕ → Prop := fun p => p ≠ 2 ∧ n.factorization p = 1 with hpr
  have hX : ∏ p ∈ n.primeFactors.filter pr, (1 + p ^ n.factorization p) =
      ∏ p ∈ n.primeFactors.filter pr, (p + 1) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2.2, pow_one, Nat.add_comm]
  have hZ : ∏ p ∈ n.primeFactors.filter pr, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors.filter pr, p := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not n.primeFactors pr
    (fun p => 1 + p ^ n.factorization p)
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not n.primeFactors pr
    (fun p => p ^ n.factorization p)
  rw [hX, hbal] at hsplit1
  rw [hZ, hself] at hsplit2
  have hWY : ∏ p ∈ n.primeFactors.filter (fun p => ¬ pr p), p ^ n.factorization p ≤
      ∏ p ∈ n.primeFactors.filter (fun p => ¬ pr p), (1 + p ^ n.factorization p) :=
    Finset.prod_le_prod' (fun p _ => Nat.le_add_left _ _)
  have hW0 : 0 < ∏ p ∈ n.primeFactors.filter (fun p => ¬ pr p), p ^ n.factorization p :=
    Finset.prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp hp).1).pos _)
  set X := ∏ p ∈ n.primeFactors.filter pr, (p + 1)
  set Z := ∏ p ∈ n.primeFactors.filter pr, p
  set Y := ∏ p ∈ n.primeFactors.filter (fun p => ¬ pr p), (1 + p ^ n.factorization p)
  set W := ∏ p ∈ n.primeFactors.filter (fun p => ¬ pr p), p ^ n.factorization p
  have hmul : X * W ≤ (2 * Z) * W := by
    calc X * W ≤ X * Y := Nat.mul_le_mul_left X hWY
      _ = 2 * n := hsplit1
      _ = (2 * Z) * W := by rw [← hsplit2, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul hW0

/-- Proof of `H1`: `1 + Σ_{p ∈ P} 1 / p ≤ ∏_{p ∈ P} (1 + 1 / p) ≤ 2`. -/
theorem h1_holds : H1 := by
  intro n hn
  have hint := prod_shift_le hn
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hP
  have hpos : ∀ p ∈ P, (0 : ℚ) < p := fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  have hbase := one_add_sum_le_prod P (fun p => 1 / (p : ℚ))
    (fun p hp => le_of_lt (one_div_pos.mpr (hpos p hp)))
  have hprod : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    field_simp [(hpos p hp).ne']
  have hZ0 : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos hpos
  have hcast : (∏ p ∈ P, ((p : ℚ) + 1)) ≤ 2 * ∏ p ∈ P, (p : ℚ) := by
    have hq := (Nat.cast_le (α := ℚ)).mpr hint
    push_cast at hq
    exact hq
  have hle2 : ∏ p ∈ P, (1 + 1 / (p : ℚ)) ≤ 2 := by
    rw [hprod, div_le_iff₀ hZ0]
    exact hcast
  linarith

/-- The step follows from `H2`, with the reciprocal bound supplied by `H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  intro h1 h2 c D hD
  obtain ⟨A, B, hAB⟩ := h2 c D hD
  refine ⟨A, B, fun n hn => ?_⟩
  intro P R hP4
  exact hAB n hn hP4 (h1 n hn)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3_H2_R3
