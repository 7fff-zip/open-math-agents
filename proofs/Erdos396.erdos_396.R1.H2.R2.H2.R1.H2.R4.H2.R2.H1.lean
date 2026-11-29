import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2
import Mathlib

open Finset

namespace OMAA6dePopcount

theorem count_one_eq_sum : ∀ l : List ℕ, (∀ x ∈ l, x < 2) → l.count 1 = l.sum
  | [], _ => rfl
  | a :: l, h => by
    have ha : a < 2 := h a (by simp)
    have ih := count_one_eq_sum l (fun x hx => h x (by simp [hx]))
    rw [List.count_cons, List.sum_cons, ih]
    interval_cases a <;> simp <;> omega

theorem bits_sum : ∀ L n : ℕ, n < 2 ^ L → ∑ k ∈ range L, n / 2 ^ k % 2 = (Nat.digits 2 n).sum := by
  intro L
  induction L with
  | zero => intro n hn; simp at hn; subst hn; simp
  | succ L ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    have h2 : n / 2 < 2 ^ L := by rw [pow_succ] at hn; omega
    have e : ∀ k, n / 2 ^ (k + 1) % 2 = n / 2 / 2 ^ k % 2 := by
      intro k; rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    simp only [e, ih (n / 2) h2, pow_zero, Nat.div_one]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · rw [Nat.digits_def' (by norm_num) hpos, List.sum_cons]; ring

theorem term (n k : ℕ) : (2 ^ (k + 1) ≤ 2 * (n % 2 ^ (k + 1))) ↔ n / 2 ^ k % 2 = 1 := by
  rw [Nat.mod_pow_succ]
  have hlt : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have hb : n / 2 ^ k % 2 < 2 := Nat.mod_lt _ (by norm_num)
  generalize n / 2 ^ k % 2 = b at hb ⊢
  generalize n % 2 ^ k = r at hlt ⊢
  rw [pow_succ]
  generalize 2 ^ k = P at hlt ⊢
  interval_cases b <;> constructor <;> intro h <;> nlinarith

theorem card_eq (n : ℕ) : ∀ L : ℕ, ((Icc 1 L).filter (fun j => 2 ^ j ≤ 2 * (n % 2 ^ j))).card
    = ∑ k ∈ range L, n / 2 ^ k % 2 := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have hs : Icc 1 (L + 1) = insert (L + 1) (Icc 1 L) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hn : L + 1 ∉ Icc 1 L := by simp
    rw [hs, Finset.filter_insert, Finset.sum_range_succ, ← ih]
    have hb : n / 2 ^ L % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : 2 ^ (L + 1) ≤ 2 * (n % 2 ^ (L + 1))
    · rw [if_pos h, Finset.card_insert_of_notMem (fun hm => hn (Finset.mem_filter.mp hm).1),
        (term n L).mp h]
    · rw [if_neg h]
      have : n / 2 ^ L % 2 ≠ 1 := fun h' => h ((term n L).mpr h')
      omega

theorem main : ∀ n : ℕ, (Nat.digits 2 n).count 1 =
    ((Finset.Icc 1 (Nat.log 2 (2 * n))).filter (fun j => 2 ^ j ≤ 2 * (n % 2 ^ j))).card := by
  intro n
  rw [card_eq, count_one_eq_sum _ (fun x hx => Nat.digits_lt_base (by norm_num) hx)]
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * n)
  rw [Nat.pow_succ] at h
  exact (bits_sum _ n (by omega)).symm

end OMAA6dePopcount

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R4_H2_R2.H1 := OMAA6dePopcount.main
