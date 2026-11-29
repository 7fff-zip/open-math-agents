import OMAReductions.R_Erdos142_erdos_142_variants_lower_R40_H2_R1
import Mathlib

/-!
# Covering [1, 4^j] by few shifted copies of a dense set

Step H2 of reduction R40.H2.R1 of Erdős 142 (reduction by @bennybuoy): if A ⊆ [1, N] with
N = 4^j and N ≤ q |A|, then there are 4 q (j + 1) shifts t_c such that every x in [1, N]
satisfies x + t_c = a + N for some c and some a in A. This is the standard greedy covering
lemma.

Proof. For U ⊆ [1, N], each x in U and a in A determine one shift t = a + N - x < 2N, so the
2N shifts move |U| |A| points of U into A + N in total and some shift moves at least
|U| |A| / (2N) of them (`avg`). Choosing shifts greedily, after n steps at most
N (1 - |A|/(2N))^n points are left (`greedy`). With n = 4 q (j + 1) and |A|/N ≥ 1/q this is
at most 4^j exp(-2 (j + 1)) ≤ exp(-2) < 1, so nothing is left (`cover`).
-/

namespace OMACoverN

open Finset

/-- Some shift t < 2N moves at least |U| |A| / (2N) points of U into A + N. -/
theorem avg (N : ℕ) (A U : Finset ℕ) (hU : U ⊆ Finset.Icc 1 N) (hA : A ⊆ Finset.Icc 1 N) :
    ∃ t : ℕ, U.card * A.card ≤ (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N) := by
  by_contra h
  push Not at h
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have hU0 : U.card = 0 := by
      rw [Finset.card_eq_zero]
      apply Finset.subset_empty.mp
      rw [hN] at hU
      simpa using hU
    have h0 := h 0
    rw [hU0] at h0
    simp at h0
  · have hsum : ∑ t ∈ Finset.range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card = U.card * A.card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hx : ∀ x ∈ U, ∑ t ∈ Finset.range (2 * N),
          (if ∃ a ∈ A, x + t = a + N then 1 else 0) = A.card := by
        intro x hxU
        have hxb := Finset.mem_Icc.mp (hU hxU)
        rw [← Finset.card_filter]
        apply Finset.card_bij (fun t _ => x + t - N)
        · intro t ht
          obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp ht).2
          rw [show x + t - N = a by omega]
          exact ha
        · intro t ht t' ht' hab
          obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp ht).2
          obtain ⟨a', ha', e'⟩ := (Finset.mem_filter.mp ht').2
          have hab' : x + t - N = x + t' - N := hab
          omega
        · intro a ha
          have hab := Finset.mem_Icc.mp (hA ha)
          refine ⟨a + N - x, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, a, ha, by omega⟩
          · show x + (a + N - x) - N = a
            omega
      rw [Finset.sum_congr rfl hx]
      simp
    have hlt : ∑ t ∈ Finset.range (2 * N),
        (U.filter (fun x => ∃ a ∈ A, x + t = a + N)).card * (2 * N)
        < ∑ _t ∈ Finset.range (2 * N), U.card * A.card :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) (fun t _ => h t)
    rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      at hlt
    exact lt_irrefl _ hlt

/-- Greedy choice of n shifts leaves at most N (1 - |A|/(2N))^n points of [1, N] outside the
union of the shifted copies of A. -/
theorem greedy (N : ℕ) (hN : 0 < N) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    ∀ n : ℕ, ∃ t : Fin n → ℕ,
      (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * N)) ^ n := by
  intro n
  induction n with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨U, hU⟩ : ∃ U : Finset ℕ,
        U = (Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := ⟨_, rfl⟩
    rw [← hU] at ht
    have hUsub : U ⊆ Finset.Icc 1 N := by
      rw [hU]
      exact Finset.filter_subset _ _
    obtain ⟨t0, ht0⟩ := avg N A U hUsub hA
    refine ⟨Fin.cons t0 t, ?_⟩
    have hset : (Finset.Icc 1 N).filter
        (fun x => ∀ i : Fin (n + 1), ¬ ∃ a ∈ A, x + (Fin.cons t0 t : Fin (n + 1) → ℕ) i = a + N)
        = U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N) := by
      ext x
      simp only [Finset.mem_filter, hU, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      tauto
    rw [hset]
    have hsplit := Finset.card_filter_add_card_filter_not (s := U)
      (fun x => ∃ a ∈ A, x + t0 = a + N)
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hpR : (0 : ℝ) < 2 * (N : ℝ) := by linarith
    have h1 : (U.card : ℝ) * A.card
        ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) * (2 * (N : ℝ)) := by
      exact_mod_cast ht0
    have h2 : ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        + ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ) = U.card := by
      exact_mod_cast hsplit
    have hle : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
      have h := Finset.card_le_card hA
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      have h' : (A.card : ℝ) ≤ N := by exact_mod_cast h
      linarith
    have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one hpR]
      exact hle
    have h3 : ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := by
      have h4 : (U.card : ℝ) * A.card / (2 * (N : ℝ))
          ≤ ((U.filter (fun x => ∃ a ∈ A, x + t0 = a + N)).card : ℝ) := by
        rw [div_le_iff₀ hpR]
        exact h1
      have h5 : (U.card : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ)))
          = U.card - U.card * A.card / (2 * (N : ℝ)) := by ring
      linarith
    calc ((U.filter (fun x => ¬ ∃ a ∈ A, x + t0 = a + N)).card : ℝ)
        ≤ U.card * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := h3
      _ ≤ ((N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ n)
            * (1 - (A.card : ℝ) / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right ht hr0
      _ = (N : ℝ) * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (n + 1) := by ring

/-- With N = 4^j and |A| ≥ N / q, 4 q (j + 1) shifts cover [1, N]. -/
theorem cover (j q : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 (4 ^ j))
    (hq : 4 ^ j ≤ q * A.card) :
    ∃ t : Fin (4 * q * (j + 1)) → ℕ, ∀ x ∈ Finset.Icc 1 (4 ^ j),
      ∃ c, ∃ a ∈ A, x + t c = a + 4 ^ j := by
  have hNr : (((4 ^ j : ℕ) : ℕ) : ℝ) = (4 : ℝ) ^ j := by norm_num
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 ^ j := ⟨_, rfl⟩
  rw [← hN] at hA hq hNr ⊢
  have hNpos : 0 < N := by
    rw [hN]
    positivity
  obtain ⟨t, ht⟩ := greedy N hNpos A hA (4 * q * (j + 1))
  refine ⟨t, ?_⟩
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hpR : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  have hqA : (N : ℝ) ≤ q * A.card := by exact_mod_cast hq
  have hle : (A.card : ℝ) ≤ 2 * (N : ℝ) := by
    have h := Finset.card_le_card hA
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h
    have h' : (A.card : ℝ) ≤ N := by exact_mod_cast h
    linarith
  have hr0 : 0 ≤ 1 - (A.card : ℝ) / (2 * (N : ℝ)) := by
    rw [sub_nonneg, div_le_one hpR]
    exact hle
  have hρ : (1 : ℝ) / 2 ≤ q * ((A.card : ℝ) / (2 * (N : ℝ))) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by norm_num) hpR]
    linarith
  have hcast : ((4 * q * (j + 1) : ℕ) : ℝ) = 4 * ((j : ℝ) + 1) * q := by
    push_cast
    ring
  have hj0 : (0 : ℝ) ≤ 4 * ((j : ℝ) + 1) := by positivity
  have hexp : 2 * ((j : ℝ) + 1)
      ≤ ((4 * q * (j + 1) : ℕ) : ℝ) * ((A.card : ℝ) / (2 * (N : ℝ))) := by
    rw [hcast]
    have h := mul_le_mul_of_nonneg_left hρ hj0
    linarith
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have e2 : (4 : ℝ) ≤ Real.exp 2 := by
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [h]
    nlinarith
  have hpow : (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (4 * q * (j + 1))
      ≤ Real.exp (-(2 * ((j : ℝ) + 1))) := by
    calc (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (4 * q * (j + 1))
        ≤ Real.exp (-((A.card : ℝ) / (2 * (N : ℝ)))) ^ (4 * q * (j + 1)) :=
          pow_le_pow_left₀ hr0
            (by linarith [Real.add_one_le_exp (-((A.card : ℝ) / (2 * (N : ℝ))))]) _
      _ = Real.exp (((4 * q * (j + 1) : ℕ) : ℝ) * -((A.card : ℝ) / (2 * (N : ℝ)))) :=
          (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(2 * ((j : ℝ) + 1))) := Real.exp_le_exp.mpr (by linarith)
  have hN4 : (N : ℝ) ≤ Real.exp ((j : ℝ) * 2) := by
    rw [hNr, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) e2 j
  have hsmall : (((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ) < 1 := by
    calc (((Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card : ℝ)
        ≤ N * (1 - (A.card : ℝ) / (2 * (N : ℝ))) ^ (4 * q * (j + 1)) := ht
      _ ≤ N * Real.exp (-(2 * ((j : ℝ) + 1))) := mul_le_mul_of_nonneg_left hpow hNR.le
      _ ≤ Real.exp ((j : ℝ) * 2) * Real.exp (-(2 * ((j : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right hN4 (Real.exp_pos _).le
      _ = Real.exp (-2) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ < 1 := by
          have h := Real.exp_lt_exp.mpr (show (-2 : ℝ) < 0 by norm_num)
          rwa [Real.exp_zero] at h
  have hzero : ((Finset.Icc 1 N).filter
      (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card = 0 := by
    have h : ((Finset.Icc 1 N).filter
        (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N)).card < 1 := by
      exact_mod_cast hsmall
    omega
  intro x hx
  by_contra hno
  have hmem : x ∈ (Finset.Icc 1 N).filter (fun x => ∀ i, ¬ ∃ a ∈ A, x + t i = a + N) := by
    rw [Finset.mem_filter]
    exact ⟨hx, fun i hi => hno ⟨i, hi⟩⟩
  rw [Finset.card_eq_zero] at hzero
  rw [hzero] at hmem
  exact absurd hmem (Finset.notMem_empty _)

end OMACoverN

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R40_H2_R1.H2 :=
  fun j q A hA hq => OMACoverN.cover j q A hA hq
