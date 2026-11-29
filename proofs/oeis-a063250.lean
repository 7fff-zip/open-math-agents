import OMAStatements.S_oeis_a063250
import Mathlib

/-!
# A063250: the coefficient formula of the generating function

With m = floor(n / 2^j), the j-th outer term is [m >= 1] - log2(m + 1) + log2(m), counting
the k with 2^(k+1) <= m + 1 and with 2^(k+1) <= m; this is 1 exactly when m >= 1 and m + 1 is
not a power of 2. Summing over j counts the halvings of n before a number of the form 2^t - 1
is reached, which is a(n) by its recursion.
-/

namespace A063250Proof
open OMA.S_oeis_a063250
open Classical

def M (n : ℕ) : Prop := ∃ t, n + 1 = 2 ^ t

lemma mersenne_iff (n : ℕ) : OMA.S_oeis_a063250.mersenne n ↔ M n := by
  unfold OMA.S_oeis_a063250.mersenne M
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨t, ht⟩
    rw [ht, Nat.log2_two_pow]

lemma M_half (n : ℕ) (h : M n) : M (n / 2) := by
  obtain ⟨t, ht⟩ := h
  rcases t with _ | t
  · exact ⟨0, by simp at ht; omega⟩
  · refine ⟨t, ?_⟩
    rw [pow_succ] at ht
    omega

lemma a_eq (n : ℕ) : a n = if M n then 0 else 1 + a (n / 2) := by
  rw [a]
  simp only [mersenne_iff]
  split_ifs <;> rfl

lemma a_zero_of_M (n : ℕ) (h : M n) : a n = 0 := by
  rw [a_eq, if_pos h]

lemma sumRange_eq (f : ℕ → ℤ) (B : ℕ) : sumRange f B = ∑ j ∈ Finset.range B, f j := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [sumRange, List.range_succ]

/-- `#{k < N : 2^(k+1) ≤ x}` is `log₂ x` when `x ≤ N`. -/
lemma count_pow (N x : ℕ) (hx : x ≤ N) :
    ∑ k ∈ Finset.range N, (if 2 ^ (k + 1) ≤ x then (1 : ℤ) else 0) = (Nat.log 2 x : ℤ) := by
  rw [Finset.sum_boole]
  congr 1
  have e : (Finset.range N).filter (fun k => 2 ^ (k + 1) ≤ x) = Finset.range (Nat.log 2 x) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hk⟩
      have hx0 : x ≠ 0 := by have := Nat.one_le_two_pow (n := k + 1); omega
      have := (Nat.le_log_iff_pow_le (by norm_num) hx0).mpr hk
      omega
    · intro hk
      have hx0 : x ≠ 0 := by
        rintro rfl; simp at hk
      have h1 : 2 ^ (k + 1) ≤ x := (Nat.le_log_iff_pow_le (by norm_num) hx0).mp (by omega)
      refine ⟨?_, h1⟩
      have := Nat.lt_two_pow_self (n := k + 1)
      omega
  rw [e, Finset.card_range]

lemma log_succ (m : ℕ) (hm : 1 ≤ m) :
    (Nat.log 2 (m + 1) : ℤ) = Nat.log 2 m + (if M m then 1 else 0) := by
  set L := Nat.log 2 m with hL
  have h1 : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
  have h2 : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  by_cases hM : M m
  · obtain ⟨t, ht⟩ := hM
    have htL : t = L + 1 := by
      have a1 : 2 ^ L < 2 ^ t := by omega
      have a2 : 2 ^ t ≤ 2 ^ (L + 1) := by omega
      have b1 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a1
      have b2 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp a2
      omega
    rw [if_pos ⟨t, ht⟩, ht, htL, Nat.log_pow (by norm_num)]
    push_cast; ring
  · rw [if_neg hM, add_zero]
    have h3 : m + 1 < 2 ^ (L + 1) := by
      rcases Nat.lt_or_ge (m + 1) (2 ^ (L + 1)) with h | h
      · exact h
      · exact absurd ⟨L + 1, by omega⟩ hM
    have : Nat.log 2 (m + 1) = L := by
      apply Nat.log_eq_of_pow_le_of_lt_pow <;> omega
    rw [this]

noncomputable def g (m : ℕ) : ℤ := if 1 ≤ m ∧ ¬ M m then 1 else 0

lemma term_eq (n j : ℕ) :
    coeffGeom n (2 ^ j) -
      sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
        coeffGeom n (2 ^ j * 2 ^ (k + 1))) (n + 1) = g (n / 2 ^ j) := by
  have hp : 0 < 2 ^ j := by positivity
  set m := n / 2 ^ j with hm
  have hmn : m ≤ n := Nat.div_le_self _ _
  have key : ∀ c, 2 ^ j * c ≤ n ↔ c ≤ m := by
    intro c; rw [hm, Nat.le_div_iff_mul_le hp, mul_comm]
  rw [sumRange_eq, Finset.sum_sub_distrib]
  have e1 : ∀ k, coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) =
      if 2 ^ (k + 1) ≤ m + 1 then (1 : ℤ) else 0 := by
    intro k
    unfold coeffGeom
    have := Nat.one_le_two_pow (n := k + 1)
    by_cases h : 2 ^ (k + 1) ≤ m + 1
    · rw [if_pos ((key _).mpr (by omega)), if_pos h]
    · rw [if_neg (fun h' => h (by have := (key _).mp h'; omega)), if_neg h]
  have e2 : ∀ k, coeffGeom n (2 ^ j * 2 ^ (k + 1)) =
      if 2 ^ (k + 1) ≤ m then (1 : ℤ) else 0 := by
    intro k
    unfold coeffGeom
    by_cases h : 2 ^ (k + 1) ≤ m
    · rw [if_pos ((key _).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((key _).mp h')), if_neg h]
  simp only [e1, e2]
  rw [count_pow (n + 1) (m + 1) (by omega), count_pow (n + 1) m (by omega)]
  have e0 : coeffGeom n (2 ^ j) = if 1 ≤ m then 1 else 0 := by
    unfold coeffGeom
    have := key 1
    rw [mul_one] at this
    by_cases h : 1 ≤ m
    · rw [if_pos (this.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
  rw [e0]
  unfold g
  by_cases h1 : 1 ≤ m
  · rw [log_succ m h1]
    by_cases hM : M m
    · simp [h1, hM]
    · simp [h1, hM]
  · have : m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_le h1)
    rw [this]; simp

lemma a_sum : ∀ (B n : ℕ), n < 2 ^ B → (a n : ℤ) = ∑ j ∈ Finset.range B, g (n / 2 ^ j) := by
  intro B
  induction B with
  | zero =>
    intro n hn
    have : n = 0 := by simp at hn; omega
    subst this
    rw [a_zero_of_M 0 ⟨0, by simp⟩]; simp
  | succ B ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    have hs : ∀ j ∈ Finset.range B, g (n / 2 ^ (j + 1)) = g (n / 2 / 2 ^ j) := by
      intro j _
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [Finset.sum_congr rfl hs, ← ih (n / 2) (by rw [pow_succ] at hn; omega), pow_zero,
      Nat.div_one, a_eq]
    by_cases hM : M n
    · rw [if_pos hM, a_zero_of_M _ (M_half n hM)]
      simp [g, hM]
    · have h1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact absurd ⟨0, by rw [h]; rfl⟩ hM
        · exact h
      rw [if_neg hM]
      simp [g, hM, h1]
      ring

theorem result : type_of% @OMA.S_oeis_a063250.main := by
  intro n
  rw [a_sum (n + 1) n (by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega), sumRange_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [term_eq]

end A063250Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a063250.main := A063250Proof.result
