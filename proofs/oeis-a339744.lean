import OMAStatements.S_oeis_a339744
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Filter
open OMA.S_oeis_a339744

namespace A339744Proof

private def divisorSum (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

private theorem decompose (n : ℕ) (hn : 0 < n) :
    ∃ d s : ℕ, n = d ^ 2 * s ∧ Squarefree s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · exact ⟨1, n, by simp, hs⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p, hp, u, hu⟩ := hs
      have hu0 : 0 < u := by by_contra! h; interval_cases u; simp_all
      have hpp : 1 < p * p := by nlinarith [hp.two_le]
      have hu' : u < n := by
        rw [hu]
        simpa using Nat.mul_lt_mul_of_pos_right hpp hu0
      obtain ⟨d, s, hds, hs'⟩ := ih u hu' hu0
      exact ⟨p*d, s, by rw [hu, hds]; ring, hs'⟩

private theorem divisorSum_le (n : ℕ) :
    divisorSum n ≤ n * (2 * n.sqrt) := by
  let S := Icc 1 n.sqrt
  have hsub : n.divisors ⊆ S ∪ S.image (fun j => n / j) := by
    intro i hi
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hi
    have hi0 : 0 < i := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
    obtain ⟨j, hj⟩ := hd
    have hj0 : 0 < j := by by_contra! h; interval_cases j; simp_all
    by_cases h : i ≤ n.sqrt
    · exact mem_union_left _ (mem_Icc.mpr ⟨hi0, h⟩)
    · have hjle : j ≤ n.sqrt := by
        by_contra! h'
        have := Nat.mul_le_mul (show n.sqrt+1 ≤ i by omega) (show n.sqrt+1 ≤ j by omega)
        nlinarith [Nat.lt_succ_sqrt' n]
      apply mem_union_right
      apply mem_image.mpr
      exact ⟨j, mem_Icc.mpr ⟨hj0,hjle⟩, by rw [hj]; exact Nat.mul_div_cancel _ hj0⟩
  have hcard : n.divisors.card ≤ 2 * n.sqrt := calc
    _ ≤ _ := card_le_card hsub
    _ ≤ S.card + (S.image (fun j => n / j)).card := card_union_le ..
    _ ≤ S.card + S.card := Nat.add_le_add_left card_image_le _
    _ = _ := by simp [S, Nat.card_Icc]; omega
  calc divisorSum n ≤ ∑ _i ∈ n.divisors, n :=
         sum_le_sum fun i hi => Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2)
           (Nat.mem_divisors.mp hi).1
       _ ≤ n * (2 * n.sqrt) := by simpa [mul_comm] using Nat.mul_le_mul_left n hcard

private theorem split (n D : ℕ) (hn : 0 < n) (h : rad n ^ 2 < divisorSum n) :
    n ≤ (2*D^4)^2 ∨ ∃ d, D < d ∧ d ≤ n ∧ d^2 ∣ n := by
  obtain ⟨d, s, hds, hs⟩ := decompose n hn
  have hd0 : d ≠ 0 := by rintro rfl; simp_all
  have hs0 : s ≠ 0 := by rintro rfl; simp_all
  have hdvd : s ∣ n := hds ▸ dvd_mul_left _ _
  have hradpos : 0 < rad n := Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
  have hr : s ≤ rad n := by
    apply Nat.le_of_dvd hradpos
    rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hradpos.ne']
    simpa [rad, Nat.primeFactors_prod_primeFactors] using Nat.primeFactors_mono hdvd hn.ne'
  by_cases hd : d ≤ D
  · left
    have hsq : s^2 < n * (2*n.sqrt) :=
      (Nat.pow_le_pow_left hr 2).trans_lt (h.trans_le (divisorSum_le n))
    have hmul := Nat.mul_lt_mul_of_pos_left hsq (show 0 < d^4 by positivity)
    have hcancel : n * n < n * (d^4 * (2*n.sqrt)) := by
      calc n*n = d^4*s^2 := by rw [hds]; ring
           _ < _ := by simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
    have hineq := Nat.lt_of_mul_lt_mul_left hcancel
    have hfinal : n < (2*D^4)*n.sqrt := by
      calc n < _ := hineq
           _ ≤ _ := by simpa [mul_assoc, mul_left_comm, mul_comm] using
                           Nat.mul_le_mul_right (2*n.sqrt) (Nat.pow_le_pow_left hd 4)
    by_contra! hbig
    have ht := Nat.le_sqrt'.mpr hbig.le
    nlinarith [Nat.sqrt_le' n, Nat.mul_le_mul_right n.sqrt ht]
  · right
    refine ⟨d, by omega, Nat.le_of_dvd hn ?_, ⟨s,hds⟩⟩
    exact hds ▸ dvd_mul_of_dvd_left (dvd_pow_self d (by decide : 2 ≠ 0)) _

private theorem tail (D : ℕ) (hD : 0 < D) (m : ℕ) :
    (∑ i ∈ range m, 1 / ((D : ℝ) + i + 1)^2) + 1 / ((D : ℝ) + m) ≤ 1 / (D : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < (D : ℝ) + m := by positivity
    have hstep : 1 / ((D : ℝ) + m + 1)^2 + 1 / ((D : ℝ) + m + 1) ≤
        1 / ((D : ℝ) + m) := by
      field_simp [hpos.ne', (by positivity : (D : ℝ) + m + 1 ≠ 0)]
      nlinarith
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc (D : ℝ) (m : ℝ) 1]
    linarith

private theorem count_le (D X : ℕ) (hD : 0 < D) :
    (((Icc 1 X).filter (fun n => rad n ^ 2 < divisorSum n)).card : ℝ)
      ≤ ((2*D^4)^2 : ℕ) + (X : ℝ) / D := by
  let C := (2*D^4)^2
  let M := fun i : ℕ => (range (X+1)).filter (fun n => n ≠ 0 ∧ (D+i+1)^2 ∣ n)
  have hsub : ((Icc 1 X).filter (fun n => rad n ^ 2 < divisorSum n)) ⊆
      Icc 1 C ∪ (range (X+1)).biUnion M := by
    intro n hn
    obtain ⟨hn,hbad⟩ := mem_filter.mp hn
    obtain ⟨hn0,hnX⟩ := mem_Icc.mp hn
    rcases split n D hn0 hbad with h | ⟨d,hd,hnd,hdvd⟩
    · exact mem_union_left _ (mem_Icc.mpr ⟨hn0,h⟩)
    · apply mem_union_right
      refine mem_biUnion.mpr ⟨d-(D+1),mem_range.mpr (by omega),?_⟩
      refine mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,?_⟩
      rwa [show D + (d-(D+1)) + 1 = d by omega]
  have hc : ((Icc 1 X).filter (fun n => rad n ^ 2 < divisorSum n)).card ≤
      C + ∑ i ∈ range (X+1), X / (D+i+1)^2 := by
    calc _ ≤ _ := card_le_card hsub
         _ ≤ _ := card_union_le ..
         _ ≤ (Icc 1 C).card + ∑ i ∈ range (X+1), (M i).card :=
           Nat.add_le_add_left card_biUnion_le _
         _ = _ := by simp [Nat.card_Icc, M, Nat.card_multiples']
  have hr : ∑ i ∈ range (X+1), ((X / (D+i+1)^2 : ℕ) : ℝ) ≤ (X : ℝ) / D := by
    calc _ ≤ ∑ i ∈ range (X+1), (X : ℝ) * (1 / ((D : ℝ)+i+1)^2) := by
           apply sum_le_sum
           intro i _
           have hden : (((D+i+1)^2 : ℕ) : ℝ) = ((D : ℝ)+i+1)^2 := by
             norm_cast
           calc ((X / (D+i+1)^2 : ℕ) : ℝ) ≤ (X : ℝ) / (((D+i+1)^2 : ℕ) : ℝ) :=
                  Nat.cast_div_le
                _ = _ := by rw [hden]; ring
         _ = _ := (mul_sum ..).symm
         _ ≤ (X : ℝ) * (1 / (D : ℝ)) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           have := tail D hD (X+1)
           linarith [show 0 ≤ 1 / ((D : ℝ) + ((X+1 : ℕ) : ℝ)) by positivity]
         _ = _ := by ring
  have hc' := (Nat.cast_le (α := ℝ)).mpr hc
  push_cast at hc'
  exact hc'.trans (add_le_add_right hr _)

theorem density : Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n => rad n ^ 2 < divisorSum n)).card : ℝ) / X)
      Filter.atTop (nhds 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < ε/2 by positivity)
  let D := k+1
  let C := (2*D^4)^2
  obtain ⟨N,hN⟩ := exists_nat_gt ((C : ℝ) / (ε/2))
  refine ⟨N+1, fun X hX => ?_⟩
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hNX : (N : ℝ) ≤ X := by exact_mod_cast (show N ≤ X by omega)
  have hC : (C : ℝ) < ε/2 * X := by
    have hh := (div_lt_iff₀ (show 0 < ε/2 by positivity)).mp (hN.trans_le hNX)
    linarith
  have hD : 1/(D : ℝ) < ε/2 := by simpa [D] using hk
  have hb := count_le D X (by dsimp [D]; omega)
  change _ ≤ (C : ℝ) + (X : ℝ) / D at hb
  simp only [Real.dist_eq, sub_zero]
  rw [abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hX0).mpr
  have hg := mul_lt_mul_of_pos_right hD hX0
  rw [div_eq_mul_inv] at hb
  rw [one_div] at hg
  nlinarith

end A339744Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a339744.main := by
  have hset (X : ℕ) : (Finset.Icc 1 X).filter isTerm =
      (Finset.Icc 1 X).filter (fun n => rad n ^ 2 < A339744Proof.divisorSum n) := by
    ext n
    simp only [Finset.mem_filter, isTerm]
    constructor
    · rintro ⟨hn, _, hσ⟩
      exact ⟨hn, by simpa only [ArithmeticFunction.sigma_apply, pow_one, A339744Proof.divisorSum]
                       using hσ⟩
    · rintro ⟨hn, hσ⟩
      exact ⟨hn, (Finset.mem_Icc.mp hn).1, by
        simpa only [ArithmeticFunction.sigma_apply, pow_one, A339744Proof.divisorSum] using hσ⟩
  simp_rw [hset]
  exact A339744Proof.density
