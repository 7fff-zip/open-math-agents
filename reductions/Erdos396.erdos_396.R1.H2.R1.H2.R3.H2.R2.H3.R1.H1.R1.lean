import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1

/-!
For each prefix of length N, mark a position of an eighteen-term window
when it has a prime divisor above the fixed square-root cutoff. The first
nineteen factorial moments of the number of marks give exact inclusion-exclusion.
The even and odd moments can therefore be estimated separately.

In the independent Dickman model the two normalized sums are approximately
6538.450134949834 and 6538.450134949252. The hypotheses use rational thresholds
strictly between those predictions. Only a lower bound on the even sum and a
cofinal upper bound on the odd sum are needed.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1

open Finset
open scoped Classical

/-- An eventual lower bound on the even factorial moments at the fixed cutoff. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ N ≥ L,
    let U := (range N).filter (fun n => 18 ≤ n)
    let w := fun n : ℕ => ((range 18).filter (fun i =>
      ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card
    6538450134949600 * N ≤ 1000000000000 *
      ∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then (w n).choose j else 0

/-- A cofinal upper bound on the odd factorial moments at the same cutoff. -/
def H2 : Prop :=
  ∀ L : ℕ, ∃ N ≥ L,
    let U := (range N).filter (fun n => 18 ≤ n)
    let w := fun n : ℕ => ((range 18).filter (fun i =>
      ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card
    1000000000000 *
      (∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then 0 else (w n).choose j)
      ≤ 6538450134949500 * N

section

private theorem signedChoose (w : ℕ) (hw : w ≤ 18) :
    (∑ j ∈ range 19, (-1 : ℤ) ^ j * (w.choose j : ℤ)) = if w = 0 then 1 else 0 := by
  rw [← Int.alternating_sum_range_choose]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro j hj hout
  have hjw : w < j := by simpa using hout
  simp [Nat.choose_eq_zero_of_lt hjw]

private theorem momentDifference (U : Finset ℕ) (w : ℕ → ℕ)
    (hw : ∀ n ∈ U, w n ≤ 18) :
    ((∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then (w n).choose j else 0 : ℕ) : ℤ) -
      ((∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then 0 else (w n).choose j : ℕ) : ℤ)
      = ((U.filter (fun n => w n = 0)).card : ℤ) := by
  calc
    _ = ∑ n ∈ U, ∑ j ∈ range 19, (-1 : ℤ) ^ j * ((w n).choose j : ℤ) := by
      simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro n _
      apply Finset.sum_congr rfl
      intro j hj
      have hj19 := mem_range.mp hj
      interval_cases j <;> norm_num
    _ = ∑ n ∈ U, if w n = 0 then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun n hn => signedChoose (w n) (hw n hn)
    _ = _ := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro n _
      by_cases h : w n = 0 <;> simp [h]

private theorem fixedCutoffDensity (hEven : H1) (hOdd : H2) :
    ∃ D : ℕ, 0 < D ∧ ∀ L : ℕ, ∃ N ≥ L,
      N < D * ((range N).filter (fun n => 18 ≤ n ∧
        ∀ i < 18, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ N)).card := by
  obtain ⟨L₀, hEven⟩ := hEven
  refine ⟨1000000000000, by decide, fun L => ?_⟩
  obtain ⟨N, hN, hOdd⟩ := hOdd (max 1 (max L L₀))
  have hL : L ≤ N := by omega
  have h₀ : L₀ ≤ N := by omega
  have hNpos : 0 < N := by omega
  refine ⟨N, hL, ?_⟩
  let U := (range N).filter (fun n => 18 ≤ n)
  let w := fun n : ℕ => ((range 18).filter (fun i =>
    ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card
  let E := ∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then (w n).choose j else 0
  let O := ∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then 0 else (w n).choose j
  have hEven' : 6538450134949600 * N ≤ 1000000000000 * E := hEven N h₀
  change 1000000000000 * O ≤ 6538450134949500 * N at hOdd
  have hw (n : ℕ) (_hn : n ∈ U) : w n ≤ 18 := by
    simpa only [w, card_range] using card_filter_le (range 18) (fun i =>
      ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)
  have hs : (E : ℤ) - (O : ℤ) = ((U.filter (fun n => w n = 0)).card : ℤ) :=
    momentDifference U w hw
  have hEvenInt : 6538450134949600 * (N : ℤ) ≤ 1000000000000 * (E : ℤ) := by
    exact_mod_cast hEven'
  have hOddInt : 1000000000000 * (O : ℤ) ≤ 6538450134949500 * (N : ℤ) := by
    exact_mod_cast hOdd
  have hcard : N < 1000000000000 * (U.filter (fun n => w n = 0)).card := by omega
  apply hcard.trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro n hn
  obtain ⟨hnU, hnw⟩ := mem_filter.mp hn
  obtain ⟨hnN, hn18⟩ := mem_filter.mp hnU
  refine mem_filter.mpr ⟨hnN, hn18, fun i hi p hp hdp => ?_⟩
  by_contra! hlarge
  have hiMem : i ∈ (range 18).filter (fun i =>
      ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2) :=
    mem_filter.mpr ⟨mem_range.mpr hi, p, hp, hdp, hlarge⟩
  exact (card_pos.mpr ⟨i, hiMem⟩).ne' hnw

private theorem exists_dvd_offset {n k p : ℕ} (hp : p.Prime)
    (h : p ∣ n.descFactorial k) : ∃ i < k, p ∣ n - i := by
  induction k with
  | zero => exact False.elim (hp.not_dvd_one h)
  | succ k ih =>
    rw [Nat.descFactorial_succ] at h
    rcases hp.dvd_mul.mp h with h | h
    · exact ⟨k, Nat.lt_succ_self _, h⟩
    · obtain ⟨i, hi, hpi⟩ := ih h
      exact ⟨i, Nat.lt_succ_of_lt hi, hpi⟩

/-- Transfer the fixed-cutoff density using the merged prime-band estimate. -/
theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 := by
  intro hEven hOdd
  obtain ⟨D, hD, hdensity⟩ := fixedCutoffDensity hEven hOdd
  let F (N : ℕ) := (range N).filter (fun n => 18 ≤ n ∧
    ∀ i < 18, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ 2 ≤ N)
  let U (N : ℕ) := (range N).filter (fun n => 18 ≤ n ∧
    ∀ p : ℕ, p.Prime → p ∣ n.descFactorial 18 → p ^ 2 ≤ n)
  let K := 4 * D
  let C := 2 * K
  obtain ⟨T, hT⟩ :=
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1.DensityLargeBand.band_zero_density 18 C K
  refine ⟨2 * D, by omega, fun L => ?_⟩
  obtain ⟨N, hN, hcount⟩ := hdensity (max L (K * (max 1 T)^2))
  refine ⟨N, (le_max_left _ _).trans hN, ?_⟩
  let A := (N / K).sqrt
  have hK : 0 < K := by dsimp [K]; omega
  have hA : max 1 T ≤ A := by
    apply Nat.le_sqrt'.mpr
    apply (Nat.le_div_iff_mul_le hK).mpr
    simpa [Nat.mul_comm] using (le_max_right L (K * (max 1 T)^2)).trans hN
  have hA1 : 1 ≤ A := (le_max_left _ _).trans hA
  have hsmall : K * A^2 ≤ N := by
    simpa only [Nat.mul_comm K (A^2)] using
      (Nat.le_div_iff_mul_le hK).mp (Nat.sqrt_le' (N / K))
  have hNbig : N < (C * A)^2 := by
    have hlo : N / K < (A+1)^2 := Nat.lt_succ_sqrt' _
    have hdiv : N < (A+1)^2 * K := (Nat.div_lt_iff_lt_mul hK).mp hlo
    have ha2 : A+1 ≤ 2*A := by omega
    calc
      N < (A+1)^2 * K := hdiv
      _ ≤ (2*A)^2 * K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha2 2)
      _ ≤ (C*A)^2 := by
        dsimp [C]
        have hm := Nat.mul_le_mul_left ((2*A)^2) (Nat.le_mul_of_pos_right K hK)
        simpa [mul_pow, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, pow_two] using hm
  let B := (range N).filter (fun n => 18 ≤ n ∧ ∃ p : ℕ, p.Prime ∧
    A ≤ p ∧ p ≤ C * A ∧ p ∣ n.descFactorial 18)
  have hBandEq : B = (range N).filter (fun n => 18 ≤ n ∧
      ∃ p ∈ (C * A).primesLE, A ≤ p ∧ p ∣ n.descFactorial 18) := by
    ext n
    simp only [B, mem_filter, Nat.mem_primesLE]
    constructor
    · rintro ⟨hn, hn18, p, hp, hAp, hpCA, hd⟩
      exact ⟨hn, hn18, p, ⟨hpCA, hp⟩, hAp, hd⟩
    · rintro ⟨hn, hn18, p, ⟨hpCA, hp⟩, hAp, hd⟩
      exact ⟨hn, hn18, p, hp, hAp, hpCA, hd⟩
  have hB : K * B.card ≤ N := by
    rw [hBandEq]
    exact hT A ((le_max_right _ _).trans hA) N
  have hsub : F N ⊆ range (A^2) ∪ U N ∪ B := by
    intro n hn
    obtain ⟨hnN, hn18, h⟩ := mem_filter.mp hn
    by_cases hlow : n < A^2
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr hlow))
    by_cases hok : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial 18 → p ^ 2 ≤ n
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hnN, hn18, hok⟩))
    obtain ⟨p, hpbad⟩ := Classical.not_forall.mp hok
    obtain ⟨hp, hpbad⟩ := Classical.not_imp.mp hpbad
    obtain ⟨hpd, hnp⟩ := Classical.not_imp.mp hpbad
    have hnp := Nat.lt_of_not_ge hnp
    obtain ⟨i, hi, hpi⟩ := exists_dvd_offset hp hpd
    have hpN := h i hi p hp hpi
    have hlowp : A ≤ p := by
      by_contra! hh
      have : p^2 ≤ A^2 := Nat.pow_le_pow_left hh.le 2
      omega
    have hupp : p ≤ C*A := by
      by_contra! hh
      have : (C*A)^2 ≤ p^2 := Nat.pow_le_pow_left hh.le 2
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨hnN, hn18, p, hp, hlowp, hupp, hpd⟩)
  have hcard : (F N).card ≤ A^2 + (U N).card + B.card := by
    calc
      _ ≤ (range (A^2) ∪ U N ∪ B).card := card_le_card hsub
      _ ≤ (range (A^2) ∪ U N).card + B.card := card_union_le _ _
      _ ≤ _ := by simpa only [card_range] using
        Nat.add_le_add_right (card_union_le (range (A^2)) (U N)) B.card
  have hmul := Nat.mul_le_mul_left D hcard
  simp only [Nat.mul_add] at hmul
  change N < D * (F N).card at hcount
  change N < 2 * D * (U N).card
  rw [Nat.mul_assoc]
  dsimp [K] at hsmall hB
  rw [Nat.mul_assoc] at hsmall hB
  omega

end

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1
