import OMAStatements.S_oeis_a325688
import Mathlib

namespace OMA.A325688Proof

open Finset OMA.S_oeis_a325688

lemma cond_iff (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (∀ u ∈ consecutive x y z, ∀ v ∈ consecutive x y z, u.sum = v.sum → u = v) ↔
      (x ≠ y + z ∧ z ≠ x + y ∧ (x = z → x = y)) := by
  simp only [consecutive, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    List.sum_cons, List.sum_nil, add_zero, List.cons.injEq, and_true, reduceCtorEq]
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact (h.1.2.2.2.2.1 e).2
    · exact (h.2.2.1.2.2.2.1 e).2
    · have := h.2.2.2.2.1.2.2.2.2.1; omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      first | exact id | (intro e; omega) | (intro e; exact ⟨by omega, by omega⟩) | (intro e; exact ⟨by omega, by omega, by omega⟩) | skip

lemma a_eq (n : ℕ) : a n = ((range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter fun t =>
    0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      (t.1 ≠ t.2.1 + t.2.2 ∧ t.2.2 ≠ t.1 + t.2.1 ∧ (t.1 = t.2.2 → t.1 = t.2.1))).card := by
  unfold a
  apply congrArg Finset.card
  ext ⟨x, y, z⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩, hs, h⟩
    exact ⟨⟨by omega, by omega, by omega⟩, by omega, by omega, by omega, hs, (cond_iff x y z (by omega) (by omega) (by omega)).1 h⟩
  · rintro ⟨⟨hx, hy, hz⟩, hx0, hy0, hz0, hs, h⟩
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, hs, (cond_iff x y z hx0 hy0 hz0).2 h⟩

lemma a_sum (n : ℕ) : a n = ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    if 0 < x ∧ 0 < y ∧ x + y < n ∧ 2 * x ≠ n ∧ n ≠ 2 * (x + y) ∧ (2 * x + y = n → x = y)
    then 1 else 0 := by
  rw [a_eq, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (n - x - y)]
  · dsimp only
    split_ifs <;> omega
  · intro z _ hz
    rw [if_neg]
    dsimp only
    omega
  · intro h
    exfalso
    exact h (by simp <;> omega)

lemma inner_Ioo (n m : ℕ) (h : m ≤ n + 1) :
    ∑ y ∈ range (n+1), (if 0 < y ∧ y < m then 1 else 0) = m - 1 := by
  rw [Finset.sum_boole]
  have : (range (n+1)).filter (fun y => 0 < y ∧ y < m) = Finset.Ioo 0 m := by
    ext y; simp; omega
  rw [this, Nat.card_Ioo]
  simp

def T (n : ℕ) : ℕ := ∑ x ∈ range (n+1), if 0 < x ∧ x < n then n - x - 1 else 0

lemma T_succ (n : ℕ) : T (n + 1) = T n + (n - 1) := by
  unfold T
  rw [Finset.sum_range_succ, if_neg (by omega), add_zero]
  rw [← inner_Ioo n n (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> omega

lemma T_eq (n : ℕ) : 2 * T n + 3 * n = n * n + 2 * (if n = 0 then 0 else 1) := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
    rw [T_succ]
    rcases n with _ | n
    · simp [T]
    · simp at ih ⊢
      nlinarith [ih]

def E (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 - 1 else 0
def F (n : ℕ) : ℕ := (n - 1) / 2 - (if n % 3 = 0 ∧ 0 < n then 1 else 0)

lemma S1 (n : ℕ) : ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    (if 0 < x ∧ 0 < y ∧ x + y < n then 1 else 0) = T n := by
  unfold T
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : 0 < x ∧ x < n
  · rw [if_pos hx, ← inner_Ioo n (n - x) (by omega)]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> omega
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    omega

lemma S2 (n : ℕ) : ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x = n then 1 else 0) = E n := by
  have h1 : ∀ x ∈ range (n+1), (∑ y ∈ range (n+1),
      (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x = n then 1 else 0)) =
      if 0 < x ∧ x < n ∧ 2 * x = n then n - x - 1 else 0 := by
    intro x _
    by_cases hx : 0 < x ∧ x < n ∧ 2 * x = n
    · rw [if_pos hx, ← inner_Ioo n (n - x) (by omega)]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> omega
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg]
      omega
  rw [Finset.sum_congr rfl h1, Finset.sum_eq_single (n / 2)]
  · unfold E; split_ifs <;> omega
  · intro b _ hb; rw [if_neg]; omega
  · intro h; exfalso; exact h (by simp <;> omega)

lemma S3 (n : ℕ) : ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ n = 2 * (x + y) then 1 else 0) = E n := by
  have h1 : ∀ x ∈ range (n+1), (∑ y ∈ range (n+1),
      (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ n = 2 * (x + y) then 1 else 0)) =
      if 0 < x ∧ x < n / 2 ∧ n % 2 = 0 then 1 else 0 := by
    intro x _
    rw [Finset.sum_eq_single (n / 2 - x)]
    · split_ifs <;> omega
    · intro b _ hb; rw [if_neg]; omega
    · intro h; exfalso; exact h (by simp <;> omega)
  rw [Finset.sum_congr rfl h1]
  unfold E
  split_ifs with h
  · rw [← inner_Ioo n (n / 2) (by omega)]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> omega
  · apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    omega

lemma S4 (n : ℕ) : ∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
    (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x + y = n ∧ x ≠ y then 1 else 0) = F n := by
  have h1 : ∀ x ∈ range (n+1), (∑ y ∈ range (n+1),
      (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x + y = n ∧ x ≠ y then 1 else 0)) =
      if 0 < x ∧ 2 * x < n ∧ 3 * x ≠ n then 1 else 0 := by
    intro x _
    rw [Finset.sum_eq_single (n - 2 * x)]
    · split_ifs <;> omega
    · intro b _ hb; rw [if_neg]; omega
    · intro h; exfalso; exact h (by simp <;> omega)
  rw [Finset.sum_congr rfl h1]
  have h2 : ∑ x ∈ range (n+1), (if 0 < x ∧ 2 * x < n ∧ 3 * x ≠ n then 1 else 0) +
      ∑ x ∈ range (n+1), (if 0 < x ∧ 3 * x = n then 1 else 0) = (n + 1) / 2 - 1 := by
    rw [← Finset.sum_add_distrib, ← inner_Ioo n ((n + 1) / 2) (by omega)]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> omega
  have h3 : ∑ x ∈ range (n+1), (if 0 < x ∧ 3 * x = n then 1 else 0) =
      if n % 3 = 0 ∧ 0 < n then 1 else 0 := by
    rw [Finset.sum_eq_single (n / 3)]
    · split_ifs <;> omega
    · intro b _ hb; rw [if_neg]; omega
    · intro h; exfalso; exact h (by simp <;> omega)
  unfold F
  rw [h3] at h2
  split_ifs at h2 ⊢ <;> omega

lemma closed (n : ℕ) : T n = a n + 2 * E n + F n := by
  have key : T n = (∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
      if 0 < x ∧ 0 < y ∧ x + y < n ∧ 2 * x ≠ n ∧ n ≠ 2 * (x + y) ∧ (2 * x + y = n → x = y)
      then 1 else 0) +
      (∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
        (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x = n then 1 else 0)) +
      (∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
        (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ n = 2 * (x + y) then 1 else 0)) +
      (∑ x ∈ range (n+1), ∑ y ∈ range (n+1),
        (if (0 < x ∧ 0 < y ∧ x + y < n) ∧ 2 * x + y = n ∧ x ≠ y then 1 else 0)) := by
    rw [← S1]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs <;> omega
  rw [key, ← a_sum, S2, S3, S4]
  ring

lemma shift (n : ℕ) (hn : 1 ≤ n) : a (n + 6) = a n + 6 * n + 6 * (n % 2) := by
  have h1 := closed n
  have h2 := closed (n + 6)
  have t1 := T_eq n
  have t2 := T_eq (n + 6)
  have e : E (n + 6) + 3 * (n % 2) = E n + 3 := by unfold E; split_ifs <;> omega
  have f : F (n + 6) = F n + 3 := by unfold F; split_ifs <;> omega
  rw [if_neg (by omega)] at t1 t2
  nlinarith

lemma a_val (n : ℕ) (hn : 1 ≤ n) : 2 * a n + 4 * E n + 2 * F n + 3 * n = n * n + 2 := by
  have h1 := closed n
  have t1 := T_eq n
  rw [if_neg (by omega)] at t1
  omega

lemma vals : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 1 ∧ a 4 = 0 ∧ a 5 = 4 ∧ a 6 = 5 ∧ a 7 = 12 ∧ a 8 = 12 ∧
    a 9 = 25 ∧ a 10 = 24 ∧ a 11 = 40 ∧ a 12 = 41 ∧ a 13 = 60 := by
  have h1 := a_val 1 (by norm_num); have h2 := a_val 2 (by norm_num)
  have h3 := a_val 3 (by norm_num); have h4 := a_val 4 (by norm_num)
  have h5 := a_val 5 (by norm_num); have h6 := a_val 6 (by norm_num)
  have h7 := a_val 7 (by norm_num); have h8 := a_val 8 (by norm_num)
  have h9 := a_val 9 (by norm_num); have h10 := a_val 10 (by norm_num)
  have h11 := a_val 11 (by norm_num); have h12 := a_val 12 (by norm_num)
  have h13 := a_val 13 (by norm_num)
  simp [E, F] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  omega

lemma rec8 (m : ℕ) : (a (m + 8) : ℤ) =
    2 * a (m + 6) + a (m + 5) - a (m + 4) - 2 * a (m + 3) + a (m + 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 6
    · obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := vals
      interval_cases m <;> simp [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
      have h := ih k (by omega)
      have s0 := shift (k + 8) (by omega)
      have s2 := shift (k + 6) (by omega)
      have s3 := shift (k + 5) (by omega)
      have s4 := shift (k + 4) (by omega)
      have s5 := shift (k + 3) (by omega)
      have s7 := shift (k + 1) (by omega)
      rw [show k + 6 + 8 = k + 8 + 6 by ring, show k + 6 + 6 = k + 6 + 6 by ring,
        show k + 6 + 5 = k + 5 + 6 by ring, show k + 6 + 4 = k + 4 + 6 by ring,
        show k + 6 + 3 = k + 3 + 6 by ring, show k + 6 + 1 = k + 1 + 6 by ring]
      rw [s0, s2, s3, s4, s5, s7]
      push_cast
      omega

open PowerSeries in
theorem main' :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2)) =
      X ^ 3 * (1 + 2 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4) ∧
    ∀ n : ℕ, 7 < n →
      (a n : ℤ) = 2 * a (n - 2) + a (n - 3) - a (n - 4) - 2 * a (n - 5) + a (n - 7) := by
  have hrec : ∀ n : ℕ, 7 < n →
      (a n : ℤ) = 2 * a (n - 2) + a (n - 3) - a (n - 4) - 2 * a (n - 5) + a (n - 7) := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simpa using rec8 m
  refine ⟨?_, hrec⟩
  rw [show ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X + X ^ 2) : PowerSeries ℤ) =
      1 - X ^ 2 - X ^ 2 - X ^ 3 + X ^ 4 + X ^ 5 + X ^ 5 - X ^ 7 by ring,
    show (X ^ 3 * (1 + 2 * X ^ 2 + 4 * X ^ 3 + 5 * X ^ 4) : PowerSeries ℤ) =
      X ^ 3 + X ^ 5 + X ^ 5 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 6 + X ^ 7 + X ^ 7 + X ^ 7 + X ^ 7 + X ^ 7
      by ring]
  ext n
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hn : 7 < n
  · have := hrec n hn
    simp only [if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 7 ≤ n by omega),
      if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega)]
    linarith
  · obtain ⟨v1, v2, v3, v4, v5, v6, v7, -⟩ := vals
    have v0 : a 0 = 0 := by decide
    interval_cases n <;> simp [v0, v1, v2, v3, v4, v5, v6, v7]

end OMA.A325688Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a325688.main := OMA.A325688Proof.main'
