import OMAStatements.S_oeis_a053001
import Mathlib.Tactic.IntervalCases

namespace OMA.R_oeis_a053001_R1

open Finset ArithmeticFunction
open scoped ArithmeticFunction

/-!
Split the convolution Λ = μ * log over factor pairs in the open square interval.
The first estimate uses small Möbius factors. The other two estimate sums of
Möbius over short quotient intervals, with cofactors on either side of √n.
-/

def H1 : Prop :=
  ∀ n : ℕ, 512 ≤ n →
    3 * (n : ℝ) / 2 ≤
      ∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
        ∑ d ∈ k.divisorsAntidiagonal.filter (fun d => d.1 ^ 10 ≤ n ^ 11),
          (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 512 ≤ n →
    -(n : ℝ) / 2 ≤
      ∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
        ∑ d ∈ (k.divisorsAntidiagonal.filter (fun d => n ^ 11 < d.1 ^ 10)).filter
            (fun d => d.2 ^ 2 ≤ n),
          (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)

def H3 : Prop :=
  ∀ n : ℕ, 512 ≤ n →
    -(n : ℝ) / 2 ≤
      ∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2),
        ∑ d ∈ (k.divisorsAntidiagonal.filter (fun d => n ^ 11 < d.1 ^ 10)).filter
            (fun d => n < d.2 ^ 2),
          (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)

theorem mangoldt_lower (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 512 ≤ n) :
    (n : ℝ) / 2 ≤ ∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2), Λ k := by
  have first := h1 n hn
  have second := h2 n hn
  have third := h3 n hn
  have lower := add_le_add first (add_le_add second third)
  rw [← sum_add_distrib, ← sum_add_distrib] at lower
  have partition :
      ∀ k : ℕ,
        let pairs := k.divisorsAntidiagonal
        let small := pairs.filter (fun d => d.1 ^ 10 ≤ n ^ 11)
        let large := pairs.filter (fun d => n ^ 11 < d.1 ^ 10)
        let weight := fun d : ℕ × ℕ => (moebius d.1 : ℝ) * Real.log (d.2 : ℝ)
        (∑ d ∈ small, weight d) +
          ((∑ d ∈ large.filter (fun d => d.2 ^ 2 ≤ n), weight d) +
            ∑ d ∈ large.filter (fun d => n < d.2 ^ 2), weight d) = Λ k := by
    intro k pairs small large weight
    have splitLarge := sum_filter_add_sum_filter_not large (fun d => d.2 ^ 2 ≤ n) weight
    have splitAll := sum_filter_add_sum_filter_not pairs (fun d => d.1 ^ 10 ≤ n ^ 11) weight
    simp only [not_le] at splitLarge splitAll
    rw [splitLarge, ← moebius_mul_log_eq_vonMangoldt, ArithmeticFunction.mul_apply]
    exact splitAll
  rw [show (3 * (n : ℝ) / 2 + (-(n : ℝ) / 2 + -(n : ℝ) / 2)) = (n : ℝ) / 2 by ring] at lower
  exact lower.trans (le_of_eq (sum_congr rfl fun k _ => partition k))

private theorem separated_powers {n a b e : ℕ} (hn : 2 ≤ n) (ha : 0 < a)
    (he : 2 ≤ e) (hab : a < b) (hlo : (n - 1) ^ 2 < a ^ e) : n ^ 2 ≤ b ^ e := by
  have hsq : (n - 1) ^ 2 < (a ^ (e - 1)) ^ 2 := by
    rw [← pow_mul]
    exact hlo.trans_le (Nat.pow_le_pow_right ha (by omega))
  have hbase : n ≤ a ^ (e - 1) := by
    have := lt_of_pow_lt_pow_left' 2 hsq
    omega
  have hstep : a ^ e + e * a ^ (e - 1) ≤ (a + 1) ^ e := by
    simpa using (pow_add_mul_le_add_pow (a := a) (b := 1) (Nat.zero_le a)
      (Nat.zero_le _) e)
  have hlarge := Nat.pow_le_pow_left (show a + 1 ≤ b by omega) e
  have hprod := Nat.mul_le_mul he hbase
  have hwidth : n ^ 2 ≤ (n - 1) ^ 2 + 2 * n := by
    have heq : n - 1 + 1 = n := by omega
    have hs := congrArg (fun j : ℕ => j ^ 2) heq
    nlinarith only [hs, heq]
  omega

private theorem same_power_in_cell {n a b e : ℕ} (hn : 2 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (he : 2 ≤ e) (hA : a ^ e ∈ Ioo ((n - 1) ^ 2) (n ^ 2))
    (hB : b ^ e ∈ Ioo ((n - 1) ^ 2) (n ^ 2)) : a ^ e = b ^ e := by
  have ha' := mem_Ioo.mp hA
  have hb' := mem_Ioo.mp hB
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (not_le_of_gt hb'.2 (separated_powers hn ha he hab ha'.1)).elim
  · rw [hab]
  · exact (not_le_of_gt ha'.2 (separated_powers hn hb he hab hb'.1)).elim

private theorem dyadic_log_square (L : ℕ) (hL : 9 ≤ L) : 4 * (L + 1) ^ 2 < 2 ^ L := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hL
  clear hL
  induction j with
  | zero => decide
  | succ j ih =>
    have hquad : 4 * (9 + j + 1 + 1) ^ 2 ≤ 2 * (4 * (9 + j + 1) ^ 2) := by
      nlinarith only [Nat.zero_le j]
    calc
      4 * (9 + j.succ + 1) ^ 2 ≤ 2 * (4 * (9 + j + 1) ^ 2) := hquad
      _ < 2 * 2 ^ (9 + j) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (9 + j.succ) := by rw [show 9 + j.succ = (9 + j) + 1 by omega, pow_succ, Nat.mul_comm]

private theorem prime_power_bound (n : ℕ) (hn : 512 ≤ n)
    (noPrime : ∀ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2), ¬Nat.Prime k) :
    (∑ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2), Λ k) < (n : ℝ) / 2 := by
  classical
  let cell := Ioo ((n - 1) ^ 2) (n ^ 2)
  let powers := cell.filter IsPrimePow
  let L := n.log2
  have hn0 : n ≠ 0 := by omega
  have hn2 : 2 ≤ n := by omega
  have hL : 9 ≤ L := (Nat.le_log2 hn0).mpr (by simpa using hn)
  have hlog : Real.log (n : ℝ) ≤ (L : ℝ) + 1 := by
    have ht : (n : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_log2_self.le
    have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hlogtwo : Real.log 2 ≤ 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      linarith
    calc
      Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) := Real.log_le_log hpos ht
      _ = ((L : ℝ) + 1) * Real.log 2 := by simp only [Real.log_pow, Nat.cast_add, Nat.cast_one]
      _ ≤ (L : ℝ) + 1 := mul_le_of_le_one_right (by positivity) hlogtwo
  have representations : ∀ k : {k // k ∈ powers},
      ∃ e p : ℕ, 2 ≤ e ∧ e < 2 * (L + 1) ∧ Nat.Prime p ∧ p ^ e = k.val := by
    intro k
    obtain ⟨hk, hp⟩ := mem_filter.mp k.property
    obtain ⟨p, e, hp, he, hrep⟩ := (isPrimePow_nat_iff _).mp hp
    have he2 : 2 ≤ e := by
      by_contra h
      have he1 : e = 1 := by omega
      have hpk : p = k.val := by simpa only [he1, pow_one] using hrep
      exact noPrime k.val hk (hpk ▸ hp)
    have limits := mem_Ioo.mp hk
    have htop : 2 ^ e < 2 ^ ((L + 1) * 2) := by
      rw [pow_mul]
      calc
        2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
        _ = k.val := hrep
        _ < n ^ 2 := limits.2
        _ < (2 ^ (L + 1)) ^ 2 := Nat.pow_lt_pow_left Nat.lt_log2_self (by decide : 2 ≠ 0)
    exact ⟨e, p, he2, by
      have := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp htop
      omega, hp, hrep⟩
  choose exponent base exponentLower exponentUpper basePrime represent using representations
  have hcard : powers.card ≤ 2 * (L + 1) := by
    rw [← card_attach (s := powers), ← card_range (2 * (L + 1))]
    apply card_le_card_of_injOn exponent (fun k _ => mem_range.mpr (exponentUpper k))
    intro k _ l _ he
    have hk := (mem_filter.mp k.property).1
    have hl := (mem_filter.mp l.property).1
    have hr : base l ^ exponent k = l.val := by rw [he]; exact represent l
    have eqPower := same_power_in_cell hn2 (basePrime k).pos (basePrime l).pos (exponentLower k)
      (by simpa only [represent k] using hk) (by simpa only [hr] using hl)
    exact Subtype.ext ((represent k).symm.trans (eqPower.trans hr))
  have hsplit : (∑ k ∈ powers, Λ k) = ∑ k ∈ cell, Λ k :=
    sum_filter_of_ne (fun _ _ hk => vonMangoldt_ne_zero_iff.mp hk)
  have hweight : ∀ k ∈ powers, Λ k ≤ (L : ℝ) + 1 := by
    intro k hk
    let z : {k // k ∈ powers} := ⟨k, hk⟩
    have hlt := (mem_Ioo.mp (mem_filter.mp hk).1).2
    have hbase : base z < n := by
      apply lt_of_pow_lt_pow_left' 2
      calc
        base z ^ 2 ≤ base z ^ exponent z :=
          Nat.pow_le_pow_right (basePrime z).pos (exponentLower z)
        _ = k := represent z
        _ < n ^ 2 := hlt
    have hprime : Λ k = Real.log (base z : ℝ) := by
      rw [← show base z ^ exponent z = k from represent z,
        vonMangoldt_apply_pow (by have := exponentLower z; omega),
        vonMangoldt_apply_prime (basePrime z)]
    rw [hprime]
    exact (Real.log_le_log (by exact_mod_cast (basePrime z).pos) (by exact_mod_cast hbase.le)).trans hlog
  have hdyadic := (dyadic_log_square L hL).trans_le (Nat.log2_self_le hn0)
  have hreal : 4 * ((L : ℝ) + 1) ^ 2 < (n : ℝ) := by exact_mod_cast hdyadic
  have hcardreal : (powers.card : ℝ) ≤ 2 * ((L : ℝ) + 1) := by exact_mod_cast hcard
  change (∑ k ∈ cell, Λ k) < (n : ℝ) / 2
  calc
    (∑ k ∈ cell, Λ k) = ∑ k ∈ powers, Λ k := hsplit.symm
    _ ≤ ∑ _k ∈ powers, ((L : ℝ) + 1) := sum_le_sum hweight
    _ = (powers.card : ℝ) * ((L : ℝ) + 1) := by simp [nsmul_eq_mul, mul_add]
    _ ≤ (2 * ((L : ℝ) + 1)) * ((L : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hcardreal (by positivity)
    _ < (n : ℝ) / 2 := by nlinarith only [hreal]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem small_witnesses : ∀ (q : ℕ), q < 8 → ∀ r : Fin 64,
    let n := q * 64 + r.val
    2 ≤ n → ∃ d : Fin 64,
      let p := n ^ 2 - 1 - d.val
      (n - 1) ^ 2 < p ∧ p < n ^ 2 ∧ 2 ≤ p ∧ Nat.minFac p = p := by
  intro q hq
  interval_cases q <;> decide +kernel

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a053001.main := by
  intro h1 h2 h3 n hn
  have witness : ∃ p : ℕ, Nat.Prime p ∧ (n - 1) ^ 2 < p ∧ p < n ^ 2 := by
    by_cases large : 512 ≤ n
    · by_contra none
      have noPrime : ∀ k ∈ Ioo ((n - 1) ^ 2) (n ^ 2), ¬Nat.Prime k := by
        intro k hk hp
        exact none ⟨k, hp, (mem_Ioo.mp hk).1, (mem_Ioo.mp hk).2⟩
      exact (not_lt_of_ge (mangoldt_lower h1 h2 h3 n large)) (prime_power_bound n large noPrime)
    · let r : Fin 64 := ⟨n % 64, Nat.mod_lt n (by decide)⟩
      have hn' : n / 64 * 64 + r.val = n := by change n / 64 * 64 + n % 64 = n; omega
      obtain ⟨d, hl, hu, hp⟩ := (show ∃ d : Fin 64,
        let p := n ^ 2 - 1 - d.val
        (n - 1) ^ 2 < p ∧ p < n ^ 2 ∧ 2 ≤ p ∧ Nat.minFac p = p by
        simpa only [hn'] using small_witnesses (n / 64) (by omega) r (by simpa only [hn'] using hn))
      exact ⟨n ^ 2 - 1 - d.val, Nat.prime_def_minFac.mpr hp, hl, hu⟩
  obtain ⟨p, hp, hl, hu⟩ := witness
  let primesBelow : Set ℕ := {q | Nat.Prime q ∧ q < n ^ 2}
  have bounded : BddAbove primesBelow := ⟨n ^ 2, fun _ h => le_of_lt h.2⟩
  exact hl.trans_le (le_csSup bounded (show p ∈ primesBelow from ⟨hp, hu⟩))

end OMA.R_oeis_a053001_R1
