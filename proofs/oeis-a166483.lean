import OMAStatements.S_oeis_a166483
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Disproof of the k = 2 case of OEIS A166483. The finite count uses
inclusion-exclusion on ordinary multiples, evaluated by the Lean kernel. -/

namespace SemiprimeCover

open OMA.S_oeis_a166483

private def witnesses : List ℕ := [4, 6, 9, 10, 14, 15, 21, 25, 35, 49]

/-- Multiples of m that avoid all the divisors in ds, in a shifted range. -/
private def avoiding (ds : List ℕ) (m N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun i => m ∣ i + 1 ∧ ∀ d ∈ ds, ¬ d ∣ i + 1

private def countAvoiding : List ℕ → ℕ → ℕ → ℕ
  | [], m, N => N / m
  | d :: ds, m, N => countAvoiding ds m N - countAvoiding ds (m.lcm d) N

private theorem countAvoiding_correct (ds : List ℕ) (m N : ℕ) :
    (avoiding ds m N).card = countAvoiding ds m N := by
  induction ds generalizing m with
  | nil => simpa [avoiding, countAvoiding] using Nat.card_multiples N m
  | cons d ds ih =>
    have included : ((avoiding ds m N).filter (fun i => d ∣ i + 1)) =
        avoiding ds (m.lcm d) N := by
      ext i
      simp only [avoiding, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hi, hm, hds⟩, hd⟩
        exact ⟨hi, Nat.lcm_dvd hm hd, hds⟩
      · rintro ⟨hi, hl, hds⟩
        exact ⟨⟨hi, (Nat.dvd_lcm_left m d).trans hl, hds⟩,
          (Nat.dvd_lcm_right m d).trans hl⟩
    have excluded : ((avoiding ds m N).filter (fun i => ¬ d ∣ i + 1)) =
        avoiding (d :: ds) m N := by
      ext i
      simp [avoiding, and_left_comm, and_comm]
    have split := Finset.card_filter_add_card_filter_not (s := avoiding ds m N)
      (fun i => d ∣ i + 1)
    rw [included, excluded, ih, ih] at split
    change _ = countAvoiding ds m N - countAvoiding ds (m.lcm d) N
    omega

private theorem covered_eq (ds : List ℕ) (N : ℕ) :
    covered ds.toFinset N = N - countAvoiding ds 1 N := by
  have zeroCase : ((Finset.range N).filter
        (fun i => ¬ ∃ d ∈ ds.toFinset, d ∣ i + 1)) = avoiding ds 1 N := by
    ext i
    simp [avoiding]
  have split := Finset.card_filter_add_card_filter_not (s := Finset.range N)
    (fun i => ∃ d ∈ ds.toFinset, d ∣ i + 1)
  rw [zeroCase, countAvoiding_correct, Finset.card_range, Finset.card_filter] at split
  change covered ds.toFinset N + countAvoiding ds 1 N = N at split
  omega

private theorem witness_count : covered witnesses.toFinset 44100 = 22164 := by
  rw [covered_eq]
  decide

private theorem repeat_period (s : Finset ℕ) (M : ℕ) (hdiv : ∀ d ∈ s, d ∣ M)
    (b : ℕ) : covered s (M*b) = b * covered s M := by
  induction b with
  | zero => simp [covered]
  | succ b ih =>
    have shift (i : ℕ) : (∃ d ∈ s, d ∣ M*b + i + 1) ↔ (∃ d ∈ s, d ∣ i+1) := by
      constructor
      · rintro ⟨d, hd, h⟩
        have off : d ∣ M*b := dvd_mul_of_dvd_left (hdiv d hd) _
        exact ⟨d, hd, (Nat.dvd_add_iff_right off).mpr (by rwa [← Nat.add_assoc])⟩
      · rintro ⟨d, hd, h⟩
        have off : d ∣ M*b := dvd_mul_of_dvd_left (hdiv d hd) _
        exact ⟨d, hd, by rw [Nat.add_assoc]; exact dvd_add off h⟩
    simp only [Nat.mul_succ, Nat.succ_mul, covered, Finset.sum_range_add, shift] at ih ⊢
    omega

private theorem included (N : ℕ) (hN : 49 ≤ N) : witnesses.toFinset ⊆ factorsThrough 2 N := by
  let primes : List ℕ := [2, 3, 5, 7]
  have prime : ∀ p ∈ primes, Nat.Prime p := by decide
  have checked : ∀ d ∈ witnesses.toFinset, 1 ≤ d ∧ d ≤ 49 ∧
      ∃ p ∈ primes, ∃ q ∈ primes, d = p*q := by
    decide
  intro d hd
  obtain ⟨hp, hl, p, hpm, q, hqm, rfl⟩ := checked d hd
  have hpp := prime p hpm
  have hqp := prime q hqm
  have hk := (Nat.perm_primeFactorsList_mul hpp.ne_zero hqp.ne_zero).length_eq
  rw [Nat.primeFactorsList_prime hpp, Nat.primeFactorsList_prime hqp] at hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hl.trans hN⟩, hk⟩

private theorem lower_bound (N : ℕ) (hN : 49 ≤ N) : (1847/3675 : ℝ) ≤ proportion 2 N := by
  have hsub := included N hN
  have hprod : 44100 ∣ period 2 N :=
    (show 44100 ∣ ∏ d ∈ witnesses.toFinset, d by decide).trans
      (Finset.prod_dvd_prod_of_subset witnesses.toFinset (factorsThrough 2 N) id hsub)
  have hp : 0 < period 2 N :=
    Finset.prod_pos fun d hd => (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
  obtain ⟨b, hb⟩ := hprod
  have hmon : covered witnesses.toFinset (period 2 N) ≤ covered (factorsThrough 2 N) (period 2 N) := by
    apply Finset.sum_le_sum
    intro i hi
    split_ifs with hw hl hl
    · rfl
    · exact (hl (by obtain ⟨d, hd, hx⟩ := hw; exact ⟨d, hsub hd, hx⟩)).elim
    · decide
    · rfl
  rw [hb, repeat_period witnesses.toFinset 44100 (by decide), witness_count] at hmon
  unfold proportion
  apply (le_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < period 2 N)).mpr
  rw [hb]
  push_cast
  have hreal : (b : ℝ) * 22164 ≤ covered (factorsThrough 2 N) (44100*b) := by exact_mod_cast hmon
  linarith

theorem refutation : ¬ (type_of% @OMA.S_oeis_a166483.main) := by
  intro claim
  have h := claim 2 (by decide)
  have bound : ∀ᶠ N in Filter.atTop, (1847/3675 : ℝ) ≤ proportion 2 N :=
    Filter.eventually_atTop.2 ⟨49, fun N hN => lower_bound N hN⟩
  have bad := ge_of_tendsto h bound
  norm_num at bad

end SemiprimeCover

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a166483.main) := SemiprimeCover.refutation
