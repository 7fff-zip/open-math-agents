import OMAStatements.S_mo_373136
import Mathlib

/-!
Write `L_i = l i`, `C_j = conj l r j` and `h - c = (L_i - 2j - 1) + C_j`, `h + c = L_i + (C_j - 2i - 1)`.
Then `h^2 - c^2 = (L_i - 2j - 1)(L_i - 2i - 1) + (2 L_i - 2j - 1) C_j + C_j (C_j - 2i - 1)`.
The first term sums to `0` along each row (`Σ_{j < m} (m - 2j - 1) = 0`) and the third along each
column (the rows meeting column `j` are exactly `0, …, C_j - 1`, since `l` is antitone). Writing
`C_j = Σ_k [j < L_k]`, the middle term is `Σ_{i,k} Σ_{j < min(L_i, L_k)} (2 L_i - 2j - 1) =
Σ_{i,k} (2 L_i m - m^2)` with `m = min(L_i, L_k)`; symmetrizing, `(L_i + L_k) m - m^2 = L_i L_k`.
-/

open Finset OMA.S_mo_373136

namespace OMA.MO373136Proof

theorem sum_odd_gap (m : ℕ) : ∑ j ∈ range m, ((m : ℤ) - 2 * j - 1) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h : ∑ j ∈ range m, (((m + 1 : ℕ) : ℤ) - 2 * j - 1) =
        ∑ j ∈ range m, (((m : ℤ) - 2 * j - 1) + 1) := by
      apply sum_congr rfl
      intro j _
      push_cast
      ring
    rw [h, sum_add_distrib, ih, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast
    ring

theorem sum_gap (a m : ℕ) :
    ∑ j ∈ range m, (2 * (a : ℤ) - 2 * j - 1) = 2 * (a : ℤ) * m - (m : ℤ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem filter_lt_range (a b : ℕ) : (range a).filter (fun j => j < b) = range (min a b) := by
  ext j
  simp only [mem_filter, mem_range, lt_min_iff]

theorem down_closed_eq_range (T : Finset ℕ) (hT : ∀ i ∈ T, ∀ i' < i, i' ∈ T) :
    T = range T.card := by
  have hsub : T ⊆ range T.card := by
    intro i hi
    rw [mem_range]
    have h1 : range (i + 1) ⊆ T := by
      intro i' hi'
      rw [mem_range] at hi'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
      · exact hT i hi i' h
      · rw [h]
        exact hi
    have h2 := card_le_card h1
    rw [card_range] at h2
    omega
  exact eq_of_subset_of_card_le hsub (by rw [card_range])

theorem minmax (a b : ℕ) :
    (a : ℤ) * ((min a b : ℕ) : ℤ) + (b : ℤ) * ((min a b : ℕ) : ℤ) - ((min a b : ℕ) : ℤ) ^ 2 =
      (a : ℤ) * b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring

end OMA.MO373136Proof

open OMA.MO373136Proof in
theorem OMA.solution : type_of% @OMA.S_mo_373136.main := by
  intro r l hl hz
  have hle : ∀ i, l i ≤ l 0 := fun i => hl (Nat.zero_le i)
  have hsum : ∀ i j, hook l r i j ^ 2 - content i j ^ 2 =
      ((l i : ℤ) - 2 * j - 1) * ((l i : ℤ) - 2 * i - 1) +
        (2 * (l i : ℤ) - 2 * j - 1) * (conj l r j : ℤ) +
        (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1) := by
    intro i j
    unfold hook content
    ring
  have hA : ∑ i ∈ range r, ∑ j ∈ range (l i),
      ((l i : ℤ) - 2 * j - 1) * ((l i : ℤ) - 2 * i - 1) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [← sum_mul, sum_odd_gap, zero_mul]
  have hT : ∀ j, (range r).filter (fun i => j < l i) = range (conj l r j) := by
    intro j
    apply down_closed_eq_range
    intro i hi i' hi'
    simp only [mem_filter, mem_range] at hi ⊢
    exact ⟨by omega, lt_of_lt_of_le hi.2 (hl hi'.le)⟩
  have hCz : ∑ i ∈ range r, ∑ j ∈ range (l i),
      (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1) = 0 := by
    calc ∑ i ∈ range r, ∑ j ∈ range (l i), (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1)
        = ∑ i ∈ range r, ∑ j ∈ range (l 0),
            (if j < l i then (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1) else 0) := by
          apply sum_congr rfl
          intro i _
          rw [← sum_filter, filter_lt_range, min_eq_right (hle i)]
      _ = ∑ j ∈ range (l 0), ∑ i ∈ range r,
            (if j < l i then (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1) else 0) := sum_comm
      _ = ∑ j ∈ range (l 0), ∑ i ∈ (range r).filter (fun i => j < l i),
            (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1) := by
          apply sum_congr rfl
          intro j _
          rw [sum_filter]
      _ = 0 := by
          apply sum_eq_zero
          intro j _
          rw [hT j, ← mul_sum, sum_odd_gap, mul_zero]
  have hconj : ∀ j, (conj l r j : ℤ) = ∑ k ∈ range r, if j < l k then (1 : ℤ) else 0 := by
    intro j
    unfold conj
    rw [sum_boole]
  have hB : ∑ i ∈ range r, ∑ j ∈ range (l i), (2 * (l i : ℤ) - 2 * j - 1) * (conj l r j : ℤ) =
      ∑ i ∈ range r, ∑ k ∈ range r,
        (2 * (l i : ℤ) * ((min (l i) (l k) : ℕ) : ℤ) - ((min (l i) (l k) : ℕ) : ℤ) ^ 2) := by
    apply sum_congr rfl
    intro i _
    simp_rw [hconj, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_lt_range, sum_gap]
  have hsym : ∑ i ∈ range r, ∑ k ∈ range r, (l k : ℤ) * ((min (l i) (l k) : ℕ) : ℤ) =
      ∑ i ∈ range r, ∑ k ∈ range r, (l i : ℤ) * ((min (l i) (l k) : ℕ) : ℤ) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro k _
    rw [min_comm]
  calc ∑ i ∈ range r, ∑ j ∈ range (l i), (hook l r i j ^ 2 - content i j ^ 2)
      = ∑ i ∈ range r, ∑ j ∈ range (l i), ((l i : ℤ) - 2 * j - 1) * ((l i : ℤ) - 2 * i - 1) +
        ∑ i ∈ range r, ∑ j ∈ range (l i), (2 * (l i : ℤ) - 2 * j - 1) * (conj l r j : ℤ) +
        ∑ i ∈ range r, ∑ j ∈ range (l i), (conj l r j : ℤ) * ((conj l r j : ℤ) - 2 * i - 1) := by
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [← sum_add_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        exact hsum i j
    _ = ∑ i ∈ range r, ∑ k ∈ range r,
          (2 * (l i : ℤ) * ((min (l i) (l k) : ℕ) : ℤ) - ((min (l i) (l k) : ℕ) : ℤ) ^ 2) := by
        rw [hA, hB, hCz, zero_add, add_zero]
    _ = ∑ i ∈ range r, ∑ k ∈ range r, ((l i : ℤ) * ((min (l i) (l k) : ℕ) : ℤ) +
            (l k : ℤ) * ((min (l i) (l k) : ℕ) : ℤ) - ((min (l i) (l k) : ℕ) : ℤ) ^ 2) +
          (∑ i ∈ range r, ∑ k ∈ range r, (l i : ℤ) * ((min (l i) (l k) : ℕ) : ℤ) -
            ∑ i ∈ range r, ∑ k ∈ range r, (l k : ℤ) * ((min (l i) (l k) : ℕ) : ℤ)) := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        rw [← sum_sub_distrib, ← sum_add_distrib]
        apply sum_congr rfl
        intro k _
        ring
    _ = ∑ i ∈ range r, ∑ k ∈ range r, (l i : ℤ) * (l k : ℤ) := by
        rw [hsym, sub_self, add_zero]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro k _
        exact minmax (l i) (l k)
    _ = (∑ i ∈ range r, (l i : ℤ)) ^ 2 := by
        rw [sq, sum_mul_sum]
