import OMAStatements.S_oeis_a105596
import Mathlib

/-! Proof. Every term `b n` of A105595 is odd: modulo 2 the n-th row sum is
`Sum_j |mu(C(n,j))| * 2^j = |mu 1| = 1` (the argument of the merged proof of oeis-a105595,
repeated here). Write `b k = 2 u_k + 1`.
* For odd `m` the reflection `k ↦ m - k` changes the sign of every term of `c m`, so `c m = 0`.
* For `m = 2n` each term is `(-1)^k (4 u_k u_{m-k} + 2 u_k + 2 u_{m-k} + 1)`. The reflection
  turns `Sum (-1)^k u_{m-k}` into `Sum (-1)^k u_k`, and `Sum_{k ≤ 2n} (-1)^k = 1`, so
  `c (2n) = 4 A + 4 B + 1`. -/

namespace OMA.P105596

open OMA.S_oeis_a105596

lemma odd_b (n : ℕ) : Odd (b n) := by
  have hsum : ∀ j : ℕ, j ≤ n →
      ∑ k ∈ Finset.range (n + 1), ((j.choose k : ℕ) : ZMod 2) = (2 : ZMod 2) ^ j := by
    intro j hj
    rw [← Nat.cast_sum]
    have h2 : ∑ k ∈ Finset.range (n + 1), j.choose k = 2 ^ j := by
      rw [← Nat.sum_range_choose j]
      exact (Finset.sum_subset (s₁ := Finset.range (j + 1)) (s₂ := Finset.range (n + 1))
        (by
          intro x hx
          exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega))
        (by
          intro x hx hx2
          exact Nat.choose_eq_zero_of_lt (by
            have h2 : ¬ x < j + 1 := fun h => hx2 (Finset.mem_range.mpr h)
            omega))).symm
    rw [h2]
    simp
  have hmain : ((b n : ℕ) : ZMod 2) = 1 := by
    rw [b, Nat.cast_sum]
    have step1 : ∀ k ∈ Finset.range (n + 1),
        ((T n k : ℕ) : ZMod 2) =
          ∑ j ∈ Finset.range (n + 1),
            (((ArithmeticFunction.moebius (n.choose j)).natAbs : ℕ) : ZMod 2) *
              ((j.choose k : ℕ) : ZMod 2) := by
      intro k _
      rw [T, ZMod.natCast_mod, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_mul, ZMod.natCast_mod]
    rw [Finset.sum_congr rfl step1]
    rw [Finset.sum_comm]
    have step3 : ∀ j ∈ Finset.range (n + 1),
        ∑ k ∈ Finset.range (n + 1),
            (((ArithmeticFunction.moebius (n.choose j)).natAbs : ℕ) : ZMod 2) *
              ((j.choose k : ℕ) : ZMod 2)
          = (((ArithmeticFunction.moebius (n.choose j)).natAbs : ℕ) : ZMod 2) *
              (2 : ZMod 2) ^ j := by
      intro j hj
      rw [← Finset.mul_sum]
      rw [hsum j (by simpa [Finset.mem_range] using hj)]
    rw [Finset.sum_congr rfl step3]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_pow hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
  exact ZMod.natCast_eq_one_iff_odd.mp hmain

lemma neg_one_pow_sub {m j : ℕ} (h : j ≤ m) : (-1 : ℤ) ^ (m - j) = (-1) ^ m * (-1) ^ j := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have hjj : ((-1 : ℤ) ^ j) * (-1) ^ j = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [Nat.add_sub_cancel_left, pow_add]
  linear_combination (-(-1 : ℤ) ^ t) * hjj

lemma alt_sum (n : ℕ) : ∑ k ∈ Finset.range (2 * n + 1), (-1 : ℤ) ^ k = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, (show Odd (2 * n + 1) from ⟨n, rfl⟩).neg_one_pow,
      (show Even (2 * n + 1 + 1) from ⟨n + 1, by ring⟩).neg_one_pow]
    norm_num

lemma c_odd (n : ℕ) : c (2 * n + 1) = 0 := by
  unfold c
  set m := 2 * n + 1 with hm
  have hm1 : (-1 : ℤ) ^ m = -1 := by
    rw [hm]; exact (show Odd (2 * n + 1) from ⟨n, rfl⟩).neg_one_pow
  have hrefl := Finset.sum_range_reflect
    (fun k => (b k : ℤ) * (-1 : ℤ) ^ k * (b (m - k) : ℤ)) (m + 1)
  have hneg : ∀ k ∈ Finset.range (m + 1),
      (b (m + 1 - 1 - k) : ℤ) * (-1 : ℤ) ^ (m + 1 - 1 - k) * (b (m - (m + 1 - 1 - k)) : ℤ) =
        -((b k : ℤ) * (-1 : ℤ) ^ k * (b (m - k) : ℤ)) := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : m + 1 - 1 - k = m - k := by omega
    rw [e, Nat.sub_sub_self hk', neg_one_pow_sub hk', hm1]
    ring
  rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hrefl
  linarith

lemma c_even (n : ℕ) : c (2 * n) % 4 = 1 := by
  unfold c
  set m := 2 * n with hm
  have hm1 : (-1 : ℤ) ^ m = 1 := by
    rw [hm]; exact (show Even (2 * n) from ⟨n, by ring⟩).neg_one_pow
  have hodd : ∀ k, ∃ u : ℤ, (b k : ℤ) = 2 * u + 1 := fun k => by
    obtain ⟨u, hu⟩ := odd_b k
    exact ⟨u, by rw [hu]; push_cast; ring⟩
  choose u hu using hodd
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (b k : ℤ) * (-1 : ℤ) ^ k * (b (m - k) : ℤ) =
        4 * ((-1 : ℤ) ^ k * (u k * u (m - k))) + 2 * ((-1 : ℤ) ^ k * u k) +
          2 * ((-1 : ℤ) ^ k * u (m - k)) + (-1 : ℤ) ^ k := by
    intro k _
    rw [hu k, hu (m - k)]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB : ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * u (m - k) =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * u k := by
    rw [← Finset.sum_range_reflect (fun k => (-1 : ℤ) ^ k * u k) (m + 1)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : m + 1 - 1 - k = m - k := by omega
    rw [e, neg_one_pow_sub hk', hm1]
    ring
  rw [hB, hm, alt_sum]
  omega

end OMA.P105596

theorem OMA.solution : type_of% @OMA.S_oeis_a105596.main :=
  fun n => ⟨OMA.P105596.c_even n, OMA.P105596.c_odd n⟩
