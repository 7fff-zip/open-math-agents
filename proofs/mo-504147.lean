import OMAStatements.S_mo_504147
import Mathlib

/-- Geometric sum: `(10^d - 1) * (1 + 10^d + ... + 10^(d(c-1))) + 1 = 10^(d c)`,
stated without subtraction (`A + 1 = 10^d`). -/
theorem OMA.rep_mul (A d : ℕ) (hA : A + 1 = 10 ^ d) (c : ℕ) :
    A * (∑ i ∈ Finset.range c, 10 ^ (d * i)) + 1 = 10 ^ (d * c) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, show d * (c + 1) = d * c + d by ring, pow_add, ← hA, ← ih]
    ring

/-- Every decimal digit of `1 + 10^d + 10^(2d) + ... + 10^(d(c-1))` is `0` or `1` (for `d ≥ 1`). -/
theorem OMA.rep_digits (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∀ x ∈ Nat.digits 10 (∑ i ∈ Finset.range c, 10 ^ (d * i)), x ≤ 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hS : ∑ i ∈ Finset.range (c + 1), 10 ^ (d * i)
        = 1 + 10 ^ d * ∑ i ∈ Finset.range c, 10 ^ (d * i) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [← pow_add]
      congr 1
      ring
    rw [hS]
    rcases Nat.eq_zero_or_pos (∑ i ∈ Finset.range c, 10 ^ (d * i)) with h0 | hpos
    · rw [h0]
      intro x hx
      simp at hx
      omega
    · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
      have key := Nat.digits_append_zeroes_append_digits (b := 10) (k := e)
        (m := ∑ i ∈ Finset.range c, 10 ^ ((e + 1) * i)) (n := 1) (by norm_num) hpos
      have h1 : Nat.digits 10 1 = [1] := by norm_num
      rw [h1] at key
      simp only [List.length_singleton] at key
      rw [show 1 + e = e + 1 by ring] at key
      rw [← key]
      intro x hx
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hx
      rcases hx with (rfl | ⟨_, rfl⟩) | hx
      · exact le_refl 1
      · exact Nat.zero_le 1
      · exact ih x hx

/-- Every decimal digit of `10^d - 1` is `9`. -/
theorem OMA.nines_digits (d : ℕ) : ∀ x ∈ Nat.digits 10 (10 ^ d - 1), x = 9 := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : 10 ^ (d + 1) - 1 = 9 + 10 * (10 ^ d - 1) := by
      have := Nat.one_le_pow d 10 (by norm_num)
      rw [pow_succ]
      omega
    rw [h, Nat.digits_add 10 (by norm_num) 9 (10 ^ d - 1) (by norm_num) (Or.inl (by norm_num))]
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact ih x hx

/-- Cuteness is unbounded: `n = 10^(2^k) - 1 = 99...9` has the `k` factorisations
`(10^(2^s) - 1) * (1 + 10^(2^s) + 10^(2*2^s) + ...)`, `s < k`, whose first factor has only the
digit `9` and whose second factor has only the digits `0` and `1`. -/
theorem OMA.solution : type_of% @OMA.S_mo_504147.main := by
  intro k
  refine ⟨10 ^ (2 ^ k) - 1, ?_⟩
  unfold OMA.S_mo_504147.cuteness
  apply Finset.le_card_of_inj_on_range (fun s => 10 ^ (2 ^ s) - 1)
  · intro s hs
    show 10 ^ (2 ^ s) - 1 ∈ _
    have hpow : 1 ≤ 10 ^ (2 ^ s) := Nat.one_le_pow _ _ (by norm_num)
    have hA : (10 ^ (2 ^ s) - 1) + 1 = 10 ^ (2 ^ s) := Nat.sub_add_cancel hpow
    have hdc : 2 ^ s * 2 ^ (k - s) = 2 ^ k := by
      rw [← pow_add]
      congr 1
      omega
    have hmul := OMA.rep_mul (10 ^ (2 ^ s) - 1) (2 ^ s) hA (2 ^ (k - s))
    rw [hdc] at hmul
    have h9 := OMA.nines_digits (2 ^ s)
    have h01 := OMA.rep_digits (2 ^ s) Nat.one_le_two_pow (2 ^ (k - s))
    have hten : 10 ^ 1 ≤ 10 ^ (2 ^ s) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have hRbig : 1 + 10 ^ (2 ^ s) ≤ ∑ i ∈ Finset.range (2 ^ (k - s)), 10 ^ (2 ^ s * i) := by
      have h2 : 2 ≤ 2 ^ (k - s) := by
        have : 2 ^ 1 ≤ 2 ^ (k - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hsub : Finset.range 2 ⊆ Finset.range (2 ^ (k - s)) := Finset.range_subset_range.mpr h2
      have := Finset.sum_le_sum_of_subset (f := fun i => 10 ^ (2 ^ s * i)) hsub
      simpa [Finset.sum_range_succ] using this
    generalize hAdef : 10 ^ (2 ^ s) - 1 = A at *
    generalize hRdef : ∑ i ∈ Finset.range (2 ^ (k - s)), 10 ^ (2 ^ s * i) = R at *
    have hA9 : 9 ≤ A := by omega
    have hn : 10 ^ (2 ^ k) - 1 = A * R := by omega
    have hdiv : (10 ^ (2 ^ k) - 1) / A = R := by
      rw [hn]
      exact Nat.mul_div_cancel_left R (by omega)
    have hAR : A < R := by omega
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨R, hn⟩, ?_⟩, by omega, ?_, ?_⟩
    · rw [hn]
      exact Nat.mul_ne_zero (by omega) (by omega)
    · rw [hdiv]
      exact hAR
    · rw [hdiv, Finset.disjoint_left]
      intro x hx hx'
      rw [List.mem_toFinset] at hx hx'
      have e9 := h9 x hx
      have e1 := h01 x hx'
      omega
  · intro i _ j _ h
    have hi' : 1 ≤ 10 ^ (2 ^ i) := Nat.one_le_pow _ _ (by norm_num)
    have hj' : 1 ≤ 10 ^ (2 ^ j) := Nat.one_le_pow _ _ (by norm_num)
    have h' : 10 ^ (2 ^ i) = 10 ^ (2 ^ j) := by
      have h2 : 10 ^ (2 ^ i) - 1 = 10 ^ (2 ^ j) - 1 := h
      omega
    have h'' : 2 ^ i = 2 ^ j := Nat.pow_right_injective (by norm_num) h'
    exact Nat.pow_right_injective (le_refl 2) h''
