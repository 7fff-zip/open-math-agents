import OMAStatements.S_oeis_a242147
import Mathlib

namespace OMA.P_oeis_a242147

-- Faulhaber power sums over Finset.range m in ℚ
private lemma sum_pow_0 (m : ℕ) :
    (∑ _k ∈ Finset.range m, (1 : ℚ)) = (m : ℚ) := by
  simp

private lemma sum_pow_1 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_2 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 2) =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_3 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 3) =
      (m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 / 4 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_4 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 4) =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) *
        (3 * (m : ℚ) ^ 2 - 3 * (m : ℚ) - 1) / 30 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_5 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 5) =
      (m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 *
        (2 * (m : ℚ) ^ 2 - 2 * (m : ℚ) - 1) / 12 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_6 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 6) =
      (m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) *
        (3 * (m : ℚ) ^ 4 - 6 * (m : ℚ) ^ 3 + 3 * (m : ℚ) + 1) / 42 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_pow_7 (m : ℕ) :
    (∑ k ∈ Finset.range m, (k : ℚ) ^ 7) =
      (m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 *
        (3 * (m : ℚ) ^ 4 - 6 * (m : ℚ) ^ 3 - (m : ℚ) ^ 2 + 4 * (m : ℚ) + 2) / 24 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

-- General helper: sum of a degree <= 7 polynomial in k over Finset.range m
private lemma sum_poly7 (m : ℕ) (c0 c1 c2 c3 c4 c5 c6 c7 : ℚ) :
    (∑ k ∈ Finset.range m,
      (c0 + c1 * (k : ℚ) + c2 * (k : ℚ) ^ 2 + c3 * (k : ℚ) ^ 3 +
       c4 * (k : ℚ) ^ 4 + c5 * (k : ℚ) ^ 5 + c6 * (k : ℚ) ^ 6 + c7 * (k : ℚ) ^ 7)) =
      c0 * (m : ℚ) +
      c1 * ((m : ℚ) * ((m : ℚ) - 1) / 2) +
      c2 * ((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6) +
      c3 * ((m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 / 4) +
      c4 * ((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) *
        (3 * (m : ℚ) ^ 2 - 3 * (m : ℚ) - 1) / 30) +
      c5 * ((m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 *
        (2 * (m : ℚ) ^ 2 - 2 * (m : ℚ) - 1) / 12) +
      c6 * ((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) *
        (3 * (m : ℚ) ^ 4 - 6 * (m : ℚ) ^ 3 + 3 * (m : ℚ) + 1) / 42) +
      c7 * ((m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 *
        (3 * (m : ℚ) ^ 4 - 6 * (m : ℚ) ^ 3 - (m : ℚ) ^ 2 + 4 * (m : ℚ) + 2) / 24) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_pow_1, sum_pow_2, sum_pow_3, sum_pow_4, sum_pow_5, sum_pow_6, sum_pow_7]
  ring

private lemma sum_poly3 (m : ℕ) (c0 c1 c2 c3 : ℚ) :
    (∑ k ∈ Finset.range m,
      (c0 + c1 * (k : ℚ) + c2 * (k : ℚ) ^ 2 + c3 * (k : ℚ) ^ 3)) =
      c0 * (m : ℚ) +
      c1 * ((m : ℚ) * ((m : ℚ) - 1) / 2) +
      c2 * ((m : ℚ) * ((m : ℚ) - 1) * (2 * (m : ℚ) - 1) / 6) +
      c3 * ((m : ℚ) ^ 2 * ((m : ℚ) - 1) ^ 2 / 4) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_pow_1, sum_pow_2, sum_pow_3]
  ring

private lemma sum_range_split {α : Type*} [AddCommMonoid α] {m a b : ℕ}
    (h : m = a + b) (f : ℕ → α) :
    (∑ i ∈ Finset.range m, f i) =
      (∑ i ∈ Finset.range a, f i) + ∑ r ∈ Finset.range b, f (a + r) := by
  rw [h, Finset.sum_range_add]

-- 2-variable and 4-variable middle sum counts
private def R4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)

private def f2 (n t : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 + p.2 = t).card

private lemma f2_eq (n t : ℕ) :
    f2 n t = if t ≤ n then t + 1 else if t ≤ 2 * n then 2 * n + 1 - t else 0 := by
  unfold f2
  have hbij :
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p => p.1 + p.2 = t).card =
      (Finset.Icc (t - n) (min t n)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      omega
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter] at hp1 hp2
      ext
      · exact heq
      · omega
    · intro a ha
      simp only [Finset.mem_Icc] at ha
      refine ⟨(a, t - a), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
  rw [hbij, Nat.card_Icc]
  split_ifs <;> omega

private def fMid (n S : ℕ) : ℕ :=
  ((R4 n).filter fun q => q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = S).card

private lemma fMid_eq_conv (n S : ℕ) :
    fMid n S = ∑ u ∈ Finset.range (S + 1), f2 n u * f2 n (S - u) := by
  unfold fMid
  have hmap : ∀ q ∈ (R4 n).filter (fun q => q.1 + q.2.1 + q.2.2.1 + q.2.2.2 = S),
      q.1 + q.2.1 ∈ Finset.range (S + 1) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_range] at hu
  unfold f2
  rw [← Finset.card_product]
  refine Finset.card_bij (fun q _ => ((q.1, q.2.1), (q.2.2.1, q.2.2.2))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, R4, Finset.mem_product, Finset.mem_range] at hq ⊢
    omega
  · intro q1 _ q2 _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨(a, b, c, d), ?_, rfl⟩
    simp only [Finset.mem_filter, R4, Finset.mem_product, Finset.mem_range]
    omega

private lemma fMid_piece1 {n S : ℕ} (hS : S ≤ n) :
    (fMid n S : ℚ) = ((S : ℚ) + 1) * ((S : ℚ) + 2) * ((S : ℚ) + 3) / 6 := by
  rw [fMid_eq_conv]
  push_cast
  have hterm : ∀ u ∈ Finset.range (S + 1),
      (f2 n u : ℚ) * (f2 n (S - u) : ℚ) =
        ((S : ℚ) + 1) + (S : ℚ) * (u : ℚ) + (-1 : ℚ) * (u : ℚ) ^ 2 + 0 * (u : ℚ) ^ 3 := by
    intro u hu
    simp only [Finset.mem_range] at hu
    have h1 : f2 n u = u + 1 := by rw [f2_eq]; rw [if_pos (by omega)]
    have h2 : f2 n (S - u) = S - u + 1 := by rw [f2_eq]; rw [if_pos (by omega)]
    rw [h1, h2]
    have hle : u ≤ S := by omega
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, sum_poly3]
  push_cast
  ring

private lemma fMid_piece2 {n t : ℕ} (ht : t ≤ n) :
    (fMid n (n + t) : ℚ) =
      (((n : ℚ) + t + 1) * ((n : ℚ) + t + 2) * ((n : ℚ) + t + 3) -
        4 * (t : ℚ) * ((t : ℚ) + 1) * ((t : ℚ) + 2)) / 6 := by
  rw [fMid_eq_conv]
  have hsplit : n + t + 1 = t + (n - t + 1) + t := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  push_cast
  have hA : (∑ u ∈ Finset.range t, (f2 n u : ℚ) * (f2 n (n + t - u) : ℚ)) =
      ∑ u ∈ Finset.range t,
        (((n : ℚ) + 1 - t) + ((n : ℚ) + 2 - t) * (u : ℚ) + (1 : ℚ) * (u : ℚ) ^ 2 + 0 * (u : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_range] at hu
    have h1 : f2 n u = u + 1 := by rw [f2_eq, if_pos (by omega)]
    have h2 : f2 n (n + t - u) = 2 * n + 1 - (n + t - u) := by
      rw [f2_eq, if_neg (by omega), if_pos (by omega)]
    rw [h1, h2]
    have hle1 : u ≤ n + t := by omega
    have hle2 : n + t - u ≤ 2 * n + 1 := by omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1]
    push_cast
    ring
  have hB : (∑ r ∈ Finset.range (n - t + 1), (f2 n (t + r) : ℚ) * (f2 n (n + t - (t + r)) : ℚ)) =
      ∑ r ∈ Finset.range (n - t + 1),
        ((((t : ℚ) + 1) * ((n : ℚ) + 1)) + ((n : ℚ) - t) * (r : ℚ) + (-1 : ℚ) * (r : ℚ) ^ 2 + 0 * (r : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have h1 : f2 n (t + r) = t + r + 1 := by rw [f2_eq, if_pos (by omega)]
    have h2 : f2 n (n + t - (t + r)) = n - r + 1 := by
      have heq : n + t - (t + r) = n - r := by omega
      rw [heq, f2_eq, if_pos (by omega)]
    rw [h1, h2]
    have hle : r ≤ n := by omega
    simp only [Nat.cast_add, Nat.cast_sub hle, Nat.cast_one]
    ring
  have hC : (∑ r ∈ Finset.range t, (f2 n (t + (n - t + 1) + r) : ℚ) * (f2 n (n + t - (t + (n - t + 1) + r)) : ℚ)) =
      ∑ r ∈ Finset.range t,
        (((n : ℚ) * (t : ℚ)) + (-((n : ℚ) + t)) * (r : ℚ) + (1 : ℚ) * (r : ℚ) ^ 2 + 0 * (r : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have heq1 : t + (n - t + 1) + r = n + 1 + r := by omega
    have heq2 : n + t - (n + 1 + r) = t - 1 - r := by omega
    rw [heq1, heq2]
    have h1 : f2 n (n + 1 + r) = n - r := by
      rw [f2_eq, if_neg (by omega), if_pos (by omega)]
      omega
    have h2 : f2 n (t - 1 - r) = t - r := by
      rw [f2_eq, if_pos (by omega)]
      omega
    rw [h1, h2]
    have hle1 : r ≤ n := by omega
    have hle2 : r ≤ t := by omega
    rw [Nat.cast_sub hle1, Nat.cast_sub hle2]
    ring
  rw [hA, hB, hC, sum_poly3, sum_poly3, sum_poly3]
  rw [Nat.cast_add, Nat.cast_sub ht]
  push_cast
  ring

private lemma fMid_piece3 {n t : ℕ} (ht : t ≤ n) :
    (fMid n (2 * n + t) : ℚ) =
      (((2 * (n : ℚ) + t + 1) * (2 * (n : ℚ) + t + 2) * (2 * (n : ℚ) + t + 3)) -
        4 * ((n : ℚ) + t) * ((n : ℚ) + t + 1) * ((n : ℚ) + t + 2) +
        6 * ((t : ℚ) - 1) * (t : ℚ) * ((t : ℚ) + 1)) / 6 := by
  rw [fMid_eq_conv]
  have hsplit : 2 * n + t + 1 = t + (n - t + 1) + t + (n - t) + t := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  push_cast
  have hZ1 : (∑ u ∈ Finset.range t, (f2 n u : ℚ) * (f2 n (2 * n + t - u) : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    simp only [Finset.mem_range] at hu
    have h2 : f2 n (2 * n + t - u) = 0 := by rw [f2_eq, if_neg (by omega), if_neg (by omega)]
    rw [h2]; simp
  have hZ2 : (∑ r ∈ Finset.range t,
      (f2 n (t + (n - t + 1) + t + (n - t) + r) : ℚ) *
      (f2 n (2 * n + t - (t + (n - t + 1) + t + (n - t) + r)) : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have h1 : f2 n (t + (n - t + 1) + t + (n - t) + r) = 0 := by
      rw [f2_eq, if_neg (by omega), if_neg (by omega)]
    rw [h1]; simp
  have hA : (∑ r ∈ Finset.range (n - t + 1),
      (f2 n (t + r) : ℚ) * (f2 n (2 * n + t - (t + r)) : ℚ)) =
      ∑ r ∈ Finset.range (n - t + 1),
        (((t : ℚ) + 1) + ((t : ℚ) + 2) * (r : ℚ) + (1 : ℚ) * (r : ℚ) ^ 2 + 0 * (r : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have h1 : f2 n (t + r) = t + r + 1 := by rw [f2_eq, if_pos (by omega)]
    have h2 : f2 n (2 * n + t - (t + r)) = r + 1 := by
      have heq : 2 * n + t - (t + r) = 2 * n - r := by omega
      rw [heq, f2_eq]
      by_cases hr0 : r = n
      · subst hr0; rw [if_pos (by omega)]; omega
      · rw [if_neg (by omega), if_pos (by omega)]; omega
    rw [h1, h2]
    push_cast
    ring
  have hB : (∑ r ∈ Finset.range t,
      (f2 n (t + (n - t + 1) + r) : ℚ) * (f2 n (2 * n + t - (t + (n - t + 1) + r)) : ℚ)) =
      ∑ r ∈ Finset.range t,
        (((n : ℚ) * ((n : ℚ) + 2 - t)) + ((t : ℚ) - 2) * (r : ℚ) + (-1 : ℚ) * (r : ℚ) ^ 2 + 0 * (r : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have heq1 : t + (n - t + 1) + r = n + 1 + r := by omega
    have heq2 : 2 * n + t - (n + 1 + r) = n + t - 1 - r := by omega
    rw [heq1, heq2]
    have h1 : f2 n (n + 1 + r) = n - r := by
      rw [f2_eq, if_neg (by omega), if_pos (by omega)]; omega
    have h2 : f2 n (n + t - 1 - r) = n + 2 - t + r := by
      rw [f2_eq]
      by_cases he : n + t - 1 - r ≤ n
      · rw [if_pos he]; omega
      · rw [if_neg he, if_pos (by omega)]; omega
    rw [h1, h2]
    have hle1 : r ≤ n := by omega
    have hle2 : t ≤ n + 2 := by omega
    rw [Nat.cast_add, Nat.cast_sub hle2, Nat.cast_sub hle1]
    push_cast
    ring
  have hC : (∑ r ∈ Finset.range (n - t),
      (f2 n (t + (n - t + 1) + t + r) : ℚ) * (f2 n (2 * n + t - (t + (n - t + 1) + t + r)) : ℚ)) =
      ∑ r ∈ Finset.range (n - t),
        ((((n : ℚ) - t) * (n : ℚ)) + (-(2 * (n : ℚ) - t)) * (r : ℚ) + (1 : ℚ) * (r : ℚ) ^ 2 + 0 * (r : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    simp only [Finset.mem_range] at hr
    have heq1 : t + (n - t + 1) + t + r = n + t + 1 + r := by omega
    have heq2 : 2 * n + t - (n + t + 1 + r) = n - 1 - r := by omega
    rw [heq1, heq2]
    have h1 : f2 n (n + t + 1 + r) = n - t - r := by
      rw [f2_eq, if_neg (by omega), if_pos (by omega)]; omega
    have h2 : f2 n (n - 1 - r) = n - r := by
      rw [f2_eq, if_pos (by omega)]; omega
    rw [h1, h2]
    have hle1 : r ≤ n - t := by omega
    have hle2 : r ≤ n := by omega
    rw [Nat.cast_sub hle1, Nat.cast_sub ht, Nat.cast_sub hle2]
    ring
  rw [hZ1, hZ2, hA, hB, hC, sum_poly3, sum_poly3, sum_poly3]
  rw [Nat.cast_add, Nat.cast_sub ht]
  push_cast
  ring

-- 4-variable outer count fOut(n, M)
private def fOut (n M : ℕ) : ℕ :=
  ((R4 n).filter fun q =>
    q.1 + q.2.1 ≤ M ∧ q.2.1 + q.2.2.1 ≤ M ∧ q.2.2.1 + q.2.2.2 ≤ M).card

private lemma card_range_filter_le (n K : ℕ) :
    ((Finset.range (n + 1)).filter fun a => a ≤ K).card = min (n + 1) (K + 1) := by
  have heq : (Finset.range (n + 1)).filter (fun a => a ≤ K) = Finset.range (min (n + 1) (K + 1)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [heq, Finset.card_range]

private lemma fOut_eq_sum (n M : ℕ) :
    fOut n M = ∑ x1 ∈ Finset.range (n + 1), ∑ x6 ∈ Finset.range (n + 1),
      if x1 + x6 ≤ M then min (n + 1) (M + 1 - x1) * min (n + 1) (M + 1 - x6) else 0 := by
  unfold fOut
  have hmap : ∀ q ∈ (R4 n).filter (fun q => q.1 + q.2.1 ≤ M ∧ q.2.1 + q.2.2.1 ≤ M ∧ q.2.2.1 + q.2.2.2 ≤ M),
      (q.2.1, q.2.2.1) ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1) := by
    intro q hq
    simp only [Finset.mem_filter, R4, Finset.mem_product, Finset.mem_range] at hq ⊢
    exact ⟨hq.1.2.1, hq.1.2.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise hmap, Finset.sum_product]
  refine Finset.sum_congr rfl fun x1 hx1 => Finset.sum_congr rfl fun x6 hx6 => ?_
  simp only [Finset.mem_range] at hx1 hx6
  split_ifs with hle
  · have h1 : min (n + 1) (M + 1 - x1) = ((Finset.range (n + 1)).filter fun x0 => x0 ≤ M - x1).card := by
      rw [card_range_filter_le]
      congr 1; omega
    have h2 : min (n + 1) (M + 1 - x6) = ((Finset.range (n + 1)).filter fun x7 => x7 ≤ M - x6).card := by
      rw [card_range_filter_le]
      congr 1; omega
    rw [h1, h2, ← Finset.card_product]
    refine Finset.card_bij (fun q _ => (q.1, q.2.2.2)) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, R4, Finset.mem_product, Finset.mem_range, Prod.mk.injEq] at hq ⊢
      omega
    · intro q1 hq1 q2 hq2 heq
      simp only [Finset.mem_filter, Prod.mk.injEq] at hq1 hq2 heq
      exact Prod.ext heq.1 (Prod.ext (hq1.2.1.trans hq2.2.1.symm) (Prod.ext (hq1.2.2.trans hq2.2.2.symm) heq.2))
    · rintro ⟨x0, x7⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hp
      refine ⟨(x0, x1, x6, x7), ?_, rfl⟩
      simp only [Finset.mem_filter, R4, Finset.mem_product, Finset.mem_range, Prod.mk.injEq, and_true]
      exact ⟨⟨hp.1.1, hx1, hx6, hp.2.1⟩, by omega, hle, by omega⟩
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun q hq => ?_)
    simp only [Finset.mem_filter, Prod.mk.injEq] at hq ⊢
    rintro ⟨rfl, rfl⟩
    exact hle hq.2.2.1

private lemma fOut_piece3 {n M : ℕ} (hM : 2 * n ≤ M) :
    (fOut n M : ℚ) = ((n : ℚ) + 1) ^ 4 := by
  rw [fOut_eq_sum]
  have hinner : ∀ x1 ∈ Finset.range (n + 1),
      (∑ x6 ∈ Finset.range (n + 1),
        if x1 + x6 ≤ M then min (n + 1) (M + 1 - x1) * min (n + 1) (M + 1 - x6) else 0) =
      (n + 1) * ((n + 1) * (n + 1)) := by
    intro x1 hx1
    simp only [Finset.mem_range] at hx1
    have hcongr : ∀ x6 ∈ Finset.range (n + 1),
        (if x1 + x6 ≤ M then min (n + 1) (M + 1 - x1) * min (n + 1) (M + 1 - x6) else 0) =
        (n + 1) * (n + 1) := by
      intro x6 hx6
      simp only [Finset.mem_range] at hx6
      rw [if_pos (by omega), min_eq_left (by omega), min_eq_left (by omega)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, smul_eq_mul]
  push_cast
  ring

private lemma sum_lin_range (a b : ℚ) (m : ℕ) :
    (∑ v ∈ Finset.range m, (a - b * (v : ℚ))) =
      a * (m : ℚ) - b * ((m : ℚ) * ((m : ℚ) - 1) / 2) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, sum_pow_1]
  ring

private lemma fOut_piece1 {n M : ℕ} (hM : M ≤ n) :
    (fOut n M : ℚ) =
      (5 * (M : ℚ) ^ 4 + 30 * (M : ℚ) ^ 3 + 67 * (M : ℚ) ^ 2 + 66 * (M : ℚ) + 24) / 24 := by
  rw [fOut_eq_sum]
  rw [sum_range_split (show n + 1 = (M + 1) + (n - M) by omega)]
  have hZ : (∑ r ∈ Finset.range (n - M), ∑ x6 ∈ Finset.range (n + 1),
      if M + 1 + r + x6 ≤ M then min (n + 1) (M + 1 - (M + 1 + r)) * min (n + 1) (M + 1 - x6) else 0) = 0 := by
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun x6 _ => ?_
    rw [if_neg (by omega)]
  rw [hZ, add_zero]
  have h1 : ∀ x1 ∈ Finset.range (M + 1),
      (∑ x6 ∈ Finset.range (n + 1),
        if x1 + x6 ≤ M then min (n + 1) (M + 1 - x1) * min (n + 1) (M + 1 - x6) else 0) =
      (M + 1 - x1) * (∑ x6 ∈ Finset.range (M + 1 - x1), (M + 1 - x6)) := by
    intro x1 hx1
    simp only [Finset.mem_range] at hx1
    rw [sum_range_split (show n + 1 = (M + 1 - x1) + (n - M + x1) by omega)]
    have hZ2 : (∑ r ∈ Finset.range (n - M + x1),
        if x1 + (M + 1 - x1 + r) ≤ M then min (n + 1) (M + 1 - x1) * min (n + 1) (M + 1 - (M + 1 - x1 + r)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg (by omega)]
    rw [hZ2, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x6 hx6 => ?_
    simp only [Finset.mem_range] at hx6
    rw [if_pos (by omega), min_eq_right (by omega), min_eq_right (by omega)]
  rw [Finset.sum_congr rfl h1]
  push_cast
  have h2 : ∀ x1 ∈ Finset.range (M + 1),
      ((M + 1 - x1 : ℕ) : ℚ) * (∑ x6 ∈ Finset.range (M + 1 - x1), ((M + 1 - x6 : ℕ) : ℚ)) =
        (((M : ℚ) + 1) ^ 2 * ((M : ℚ) + 2) / 2) +
        (-(3 / 2 : ℚ) - 2 * (M : ℚ) - (1 / 2 : ℚ) * (M : ℚ) ^ 2) * (x1 : ℚ) +
        (-(1 / 2 : ℚ) * (M : ℚ)) * (x1 : ℚ) ^ 2 +
        (1 / 2 : ℚ) * (x1 : ℚ) ^ 3 := by
    intro x1 hx1
    simp only [Finset.mem_range] at hx1
    have hinner : (∑ x6 ∈ Finset.range (M + 1 - x1), ((M + 1 - x6 : ℕ) : ℚ)) =
        ∑ x6 ∈ Finset.range (M + 1 - x1), (((M : ℚ) + 1) - 1 * (x6 : ℚ)) := by
      refine Finset.sum_congr rfl fun x6 hx6 => ?_
      simp only [Finset.mem_range] at hx6
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [hinner, sum_lin_range, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Finset.sum_congr rfl h2, sum_poly3]
  push_cast
  ring

private lemma fOut_piece2 {n k : ℕ} (hk : k ≤ n) :
    (fOut n (n + k) : ℚ) =
      (5 * (n : ℚ) ^ 4 + (20 * (k : ℚ) + 30) * (n : ℚ) ^ 3 +
       (18 * (k : ℚ) ^ 2 + 78 * (k : ℚ) + 67) * (n : ℚ) ^ 2 +
       (-20 * (k : ℚ) ^ 3 + 6 * (k : ℚ) ^ 2 + 90 * (k : ℚ) + 66) * (n : ℚ) +
       ((k : ℚ) ^ 4 - 18 * (k : ℚ) ^ 3 - 13 * (k : ℚ) ^ 2 + 30 * (k : ℚ) + 24)) / 24 := by
  rw [fOut_eq_sum]
  rw [sum_range_split (show n + 1 = k + (n - k + 1) by omega)]
  have hTop : ∀ x1 ∈ Finset.range k,
      (∑ x6 ∈ Finset.range (n + 1),
        if x1 + x6 ≤ n + k then min (n + 1) (n + k + 1 - x1) * min (n + 1) (n + k + 1 - x6) else 0) =
      k * ((n + 1) * (n + 1)) + (n + 1) * (∑ u ∈ Finset.range (n - k + 1), (n + 1 - u)) := by
    intro x1 hx1
    simp only [Finset.mem_range] at hx1
    rw [sum_range_split (show n + 1 = k + (n - k + 1) by omega)]
    have hA : (∑ x6 ∈ Finset.range k,
        if x1 + x6 ≤ n + k then min (n + 1) (n + k + 1 - x1) * min (n + 1) (n + k + 1 - x6) else 0) =
        k * ((n + 1) * (n + 1)) := by
      have hc : ∀ x6 ∈ Finset.range k,
          (if x1 + x6 ≤ n + k then min (n + 1) (n + k + 1 - x1) * min (n + 1) (n + k + 1 - x6) else 0) =
          (n + 1) * (n + 1) := by
        intro x6 hx6
        simp only [Finset.mem_range] at hx6
        rw [if_pos (by omega), min_eq_left (by omega), min_eq_left (by omega)]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hB : (∑ u ∈ Finset.range (n - k + 1),
        if x1 + (k + u) ≤ n + k then min (n + 1) (n + k + 1 - x1) * min (n + 1) (n + k + 1 - (k + u)) else 0) =
        (n + 1) * (∑ u ∈ Finset.range (n - k + 1), (n + 1 - u)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      simp only [Finset.mem_range] at hu
      rw [if_pos (by omega), min_eq_left (by omega), min_eq_right (by omega)]
      congr 1; omega
    rw [hA, hB]
  have hBot : ∀ u ∈ Finset.range (n - k + 1),
      (∑ x6 ∈ Finset.range (n + 1),
        if k + u + x6 ≤ n + k then min (n + 1) (n + k + 1 - (k + u)) * min (n + 1) (n + k + 1 - x6) else 0) =
      k * ((n + 1 - u) * (n + 1)) +
      (n + 1 - u) * (∑ v ∈ Finset.range (n - k + 1 - u), (n + 1 - v)) := by
    intro u hu
    simp only [Finset.mem_range] at hu
    rw [sum_range_split (show n + 1 = k + (n - k + 1) by omega)]
    have hC : (∑ x6 ∈ Finset.range k,
        if k + u + x6 ≤ n + k then min (n + 1) (n + k + 1 - (k + u)) * min (n + 1) (n + k + 1 - x6) else 0) =
        k * ((n + 1 - u) * (n + 1)) := by
      have hc : ∀ x6 ∈ Finset.range k,
          (if k + u + x6 ≤ n + k then min (n + 1) (n + k + 1 - (k + u)) * min (n + 1) (n + k + 1 - x6) else 0) =
          (n + 1 - u) * (n + 1) := by
        intro x6 hx6
        simp only [Finset.mem_range] at hx6
        rw [if_pos (by omega), min_eq_right (by omega), min_eq_left (by omega)]
        congr 1; omega
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hD : (∑ v ∈ Finset.range (n - k + 1),
        if k + u + (k + v) ≤ n + k then min (n + 1) (n + k + 1 - (k + u)) * min (n + 1) (n + k + 1 - (k + v)) else 0) =
        (n + 1 - u) * (∑ v ∈ Finset.range (n - k + 1 - u), (n + 1 - v)) := by
      rw [sum_range_split (show n - k + 1 = (n - k + 1 - u) + u by omega)]
      have hZ : (∑ r ∈ Finset.range u,
          if k + u + (k + (n - k + 1 - u + r)) ≤ n + k then
            min (n + 1) (n + k + 1 - (k + u)) * min (n + 1) (n + k + 1 - (k + (n - k + 1 - u + r))) else 0) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [if_neg (by omega)]
      rw [hZ, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [Finset.mem_range] at hv
      rw [if_pos (by omega), min_eq_right (by omega), min_eq_right (by omega)]
      have e1 : n + k + 1 - (k + u) = n + 1 - u := by omega
      have e2 : n + k + 1 - (k + v) = n + 1 - v := by omega
      rw [e1, e2]
    rw [hC, hD]
  rw [Finset.sum_congr rfl hTop, Finset.sum_congr rfl hBot, Finset.sum_const, Finset.card_range, smul_eq_mul]
  push_cast
  have hsumB : (∑ u ∈ Finset.range (n - k + 1), ((n + 1 - u : ℕ) : ℚ)) =
      (((n : ℚ) - k + 1) * ((n : ℚ) + k + 2)) / 2 := by
    have hcongr : ∀ u ∈ Finset.range (n - k + 1), ((n + 1 - u : ℕ) : ℚ) = ((n : ℚ) + 1) - 1 * (u : ℚ) := by
      intro u hu; simp only [Finset.mem_range] at hu
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Finset.sum_congr rfl hcongr, sum_lin_range, Nat.cast_add, Nat.cast_sub hk]
    push_cast; ring
  have hsumBot : (∑ u ∈ Finset.range (n - k + 1),
      ((k : ℚ) * (((n + 1 - u : ℕ) : ℚ) * ((n : ℚ) + 1)) +
        ((n + 1 - u : ℕ) : ℚ) * (∑ v ∈ Finset.range (n - k + 1 - u), ((n + 1 - v : ℕ) : ℚ)))) =
      ∑ u ∈ Finset.range (n - k + 1),
        (((k : ℚ) * ((n : ℚ) + 1) ^ 2 + ((n : ℚ) + 1) * (((n : ℚ) - k + 1) * ((n : ℚ) + k + 2) / 2)) +
         (-(k : ℚ) * ((n : ℚ) + 1) - (((n : ℚ) - k + 1) * ((n : ℚ) + k + 2) / 2) - ((n : ℚ) + 1) * (2 * (k : ℚ) + 1) / 2) * (u : ℚ) +
         ((2 * (k : ℚ) - (n : ℚ)) / 2) * (u : ℚ) ^ 2 +
         (1 / 2 : ℚ) * (u : ℚ) ^ 3) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_range] at hu
    have hinner : (∑ v ∈ Finset.range (n - k + 1 - u), ((n + 1 - v : ℕ) : ℚ)) =
        ∑ v ∈ Finset.range (n - k + 1 - u), (((n : ℚ) + 1) - 1 * (v : ℚ)) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      simp only [Finset.mem_range] at hv
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hinner, sum_lin_range]
    simp only [Nat.cast_sub (by omega : u ≤ n + 1), Nat.cast_sub (by omega : u ≤ n - k + 1),
      Nat.cast_add, Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [hsumB, hsumBot, sum_poly3, Nat.cast_add, Nat.cast_sub hk]
  push_cast
  ring

-- Combinatorial bridge: a(n) = sum_{S=0}^{3n} fMid(n, S) * fOut(n, 3n - S)
private lemma good_iff {n : ℕ} (x : Fin 8 → Fin (n + 1)) :
    OMA.S_oeis_a242147.good x = true ↔
      (x 0).1 + (x 1).1 + ((x 2).1 + (x 3).1 + (x 4).1 + (x 5).1) ≤ 3 * n ∧
      (x 1).1 + (x 6).1 + ((x 2).1 + (x 3).1 + (x 4).1 + (x 5).1) ≤ 3 * n ∧
      (x 6).1 + (x 7).1 + ((x 2).1 + (x 3).1 + (x 4).1 + (x 5).1) ≤ 3 * n := by
  unfold OMA.S_oeis_a242147.good
  rw [decide_eq_true_eq]
  have hsum : ∀ (i : ℕ) (hi : i < 3),
      (∑ t ∈ Finset.range 6, OMA.S_oeis_a242147.get x (i + t)) =
      (x ⟨i, by omega⟩).1 + (x ⟨i + 1, by omega⟩).1 + (x ⟨i + 2, by omega⟩).1 +
      (x ⟨i + 3, by omega⟩).1 + (x ⟨i + 4, by omega⟩).1 + (x ⟨i + 5, by omega⟩).1 := by
    intro i hi
    have h6 : Finset.range 6 = {0, 1, 2, 3, 4, 5} := by decide
    rw [h6]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
    simp only [OMA.S_oeis_a242147.get, show i + 0 < 8 by omega, show i + 1 < 8 by omega,
      show i + 2 < 8 by omega, show i + 3 < 8 by omega, show i + 4 < 8 by omega,
      show i + 5 < 8 by omega, ↓reduceDIte]
    simp only [Nat.add_zero, add_assoc]
  constructor
  · intro h
    have h0 := h 0 (by omega); rw [hsum 0 (by omega)] at h0
    have h1 := h 1 (by omega); rw [hsum 1 (by omega)] at h1
    have h2 := h 2 (by omega); rw [hsum 2 (by omega)] at h2
    change (x 0).1 + (x 1).1 + (x 2).1 + (x 3).1 + (x 4).1 + (x 5).1 ≤ 3 * n at h0
    change (x 1).1 + (x 2).1 + (x 3).1 + (x 4).1 + (x 5).1 + (x 6).1 ≤ 3 * n at h1
    change (x 2).1 + (x 3).1 + (x 4).1 + (x 5).1 + (x 6).1 + (x 7).1 ≤ 3 * n at h2
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨h0, h1, h2⟩ i hi
    rw [hsum i hi]
    interval_cases i
    · change (x 0).1 + (x 1).1 + (x 2).1 + (x 3).1 + (x 4).1 + (x 5).1 ≤ 3 * n; omega
    · change (x 1).1 + (x 2).1 + (x 3).1 + (x 4).1 + (x 5).1 + (x 6).1 ≤ 3 * n; omega
    · change (x 2).1 + (x 3).1 + (x 4).1 + (x 5).1 + (x 6).1 + (x 7).1 ≤ 3 * n; omega

private lemma a_eq_conv (n : ℕ) :
    OMA.S_oeis_a242147.a n = ∑ S ∈ Finset.range (3 * n + 1), (fMid n S : ℤ) * (fOut n (3 * n - S) : ℤ) := by
  unfold OMA.S_oeis_a242147.a
  norm_cast
  have hmap : ∀ x ∈ (Finset.univ : Finset (Fin 8 → Fin (n + 1))).filter (fun x => OMA.S_oeis_a242147.good x),
      (x 2).1 + (x 3).1 + (x 4).1 + (x 5).1 ∈ Finset.range (3 * n + 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_iff] at hx
    simp only [Finset.mem_range]
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun S hS => ?_
  simp only [Finset.mem_range] at hS
  unfold fMid fOut
  rw [← Finset.card_product]
  refine Finset.card_bij
    (fun x _ => (((x 2).1, (x 3).1, (x 4).1, (x 5).1), ((x 0).1, (x 1).1, (x 6).1, (x 7).1)))
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_iff] at hx
    simp only [Finset.mem_product, Finset.mem_filter, R4, Finset.mem_range]
    have hx0 := (x 0).2; have hx1 := (x 1).2; have hx2 := (x 2).2; have hx3 := (x 3).2
    have hx4 := (x 4).2; have hx5 := (x 5).2; have hx6 := (x 6).2; have hx7 := (x 7).2
    refine ⟨⟨⟨hx2, hx3, hx4, hx5⟩, hx.2⟩, ⟨⟨hx0, hx1, hx6, hx7⟩, by omega, by omega, by omega⟩⟩
  · intro x1 _ x2 _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨⟨e2, e3, e4, e5⟩, ⟨e0, e1, e6, e7⟩⟩
    funext i
    fin_cases i <;> exact Fin.ext (by assumption)
  · rintro ⟨⟨x2, x3, x4, x5⟩, ⟨x0, x1, x6, x7⟩⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, R4, Finset.mem_range] at hp
    rcases hp with ⟨⟨⟨h2, h3, h4, h5⟩, hsum⟩, ⟨⟨h0, h1, h6, h7⟩, hc1, hc2, hc3⟩⟩
    let x : Fin 8 → Fin (n + 1) := fun i =>
      match i.1 with
      | 0 => ⟨x0, h0⟩
      | 1 => ⟨x1, h1⟩
      | 2 => ⟨x2, h2⟩
      | 3 => ⟨x3, h3⟩
      | 4 => ⟨x4, h4⟩
      | 5 => ⟨x5, h5⟩
      | 6 => ⟨x6, h6⟩
      | _ => ⟨x7, h7⟩
    refine ⟨x, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, good_iff]
    have e0 : (x 0).1 = x0 := rfl; have e1 : (x 1).1 = x1 := rfl
    have e2 : (x 2).1 = x2 := rfl; have e3 : (x 3).1 = x3 := rfl
    have e4 : (x 4).1 = x4 := rfl; have e5 : (x 5).1 = x5 := rfl
    have e6 : (x 6).1 = x6 := rfl; have e7 : (x 7).1 = x7 := rfl
    rw [e0, e1, e2, e3, e4, e5, e6, e7]
    exact ⟨⟨by omega, by omega, by omega⟩, hsum⟩

-- Closed-form degree-8 polynomial for a(n)
private lemma a_poly (n : ℕ) :
    (OMA.S_oeis_a242147.a n : ℚ) =
      (6813 * (n : ℚ) ^ 8 + 59876 * (n : ℚ) ^ 7 + 230146 * (n : ℚ) ^ 6 +
       507584 * (n : ℚ) ^ 5 + 705397 * (n : ℚ) ^ 4 + 636524 * (n : ℚ) ^ 3 +
       368044 * (n : ℚ) ^ 2 + 126576 * (n : ℚ) + 20160) / 20160 := by
  rw [a_eq_conv]
  have hsplit : 3 * n + 1 = n + n + (n + 1) := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  push_cast
  have hP1 : (∑ S ∈ Finset.range n, (fMid n S : ℚ) * (fOut n (3 * n - S) : ℚ)) =
      ∑ S ∈ Finset.range n,
        (((n : ℚ) + 1) ^ 4 +
         (11 / 6 : ℚ) * ((n : ℚ) + 1) ^ 4 * (S : ℚ) +
         (1 : ℚ) * ((n : ℚ) + 1) ^ 4 * (S : ℚ) ^ 2 +
         (1 / 6 : ℚ) * ((n : ℚ) + 1) ^ 4 * (S : ℚ) ^ 3 +
         0 * (S : ℚ) ^ 4 + 0 * (S : ℚ) ^ 5 + 0 * (S : ℚ) ^ 6 + 0 * (S : ℚ) ^ 7) := by
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_range] at hS
    rw [fMid_piece1 (by omega), fOut_piece3 (by omega)]
    ring
  have hP2 : (∑ t ∈ Finset.range n, (fMid n (n + t) : ℚ) * (fOut n (3 * n - (n + t)) : ℚ)) =
      ∑ t ∈ Finset.range n,
        (let nn := (n : ℚ)
        ((1 : ℚ) + (35 / 6 : ℚ) * nn + (43 / 3 : ℚ) * nn ^ 2 + (115 / 6 : ℚ) * nn ^ 3 + (15 : ℚ) * nn ^ 4 + (41 / 6 : ℚ) * nn ^ 5 + (5 / 3 : ℚ) * nn ^ 6 + (1 / 6 : ℚ) * nn ^ 7) +
        ((-3 / 4 : ℚ) + (-23 / 24 : ℚ) * nn + (139 / 36 : ℚ) * nn ^ 2 + (83 / 8 : ℚ) * nn ^ 3 + (86 / 9 : ℚ) * nn ^ 4 + (15 / 4 : ℚ) * nn ^ 5 + (1 / 2 : ℚ) * nn ^ 6) * (t : ℚ) +
        ((-13 / 6 : ℚ) + (-1487 / 144 : ℚ) * nn + (-197 / 12 : ℚ) * nn ^ 2 + (-1465 / 144 : ℚ) * nn ^ 3 + (-19 / 12 : ℚ) * nn ^ 4 + (1 / 4 : ℚ) * nn ^ 5) * (t : ℚ) ^ 2 +
        ((59 / 48 : ℚ) + (-847 / 144 : ℚ) * nn ^ 2 + (-143 / 24 : ℚ) * nn ^ 3 + (-41 / 36 : ℚ) * nn ^ 4) * (t : ℚ) ^ 3 +
        ((19 / 12 : ℚ) + (179 / 36 : ℚ) * nn + (3 : ℚ) * nn ^ 2 + (-59 / 144 : ℚ) * nn ^ 3) * (t : ℚ) ^ 4 +
        ((-11 / 24 : ℚ) + (19 / 24 : ℚ) * nn + (53 / 48 : ℚ) * nn ^ 2) * (t : ℚ) ^ 5 +
        ((-5 / 12 : ℚ) + (-5 / 16 : ℚ) * nn) * (t : ℚ) ^ 6 +
        ((-1 / 48 : ℚ)) * (t : ℚ) ^ 7) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_range] at ht
    have heq : 3 * n - (n + t) = n + (n - t) := by omega
    rw [heq, fMid_piece2 (by omega), fOut_piece2 (by omega)]
    rw [Nat.cast_sub (by omega)]
    ring
  have hP3 : (∑ t ∈ Finset.range (n + 1), (fMid n (n + n + t) : ℚ) * (fOut n (3 * n - (n + n + t)) : ℚ)) =
      ∑ t ∈ Finset.range (n + 1),
        (let nn := (n : ℚ)
        ((1 : ℚ) + (61 / 12 : ℚ) * nn + (269 / 24 : ℚ) * nn ^ 2 + (1003 / 72 : ℚ) * nn ^ 3 + (253 / 24 : ℚ) * nn ^ 4 + (349 / 72 : ℚ) * nn ^ 5 + (5 / 4 : ℚ) * nn ^ 6 + (5 / 36 : ℚ) * nn ^ 7) +
        ((-13 / 4 : ℚ) + (-107 / 8 : ℚ) * nn + (-3409 / 144 : ℚ) * nn ^ 2 + (-557 / 24 : ℚ) * nn ^ 3 + (-637 / 48 : ℚ) * nn ^ 4 + (-25 / 6 : ℚ) * nn ^ 5 + (-5 / 9 : ℚ) * nn ^ 6) * (t : ℚ) +
        ((19 / 6 : ℚ) + (335 / 36 : ℚ) * nn + (143 / 12 : ℚ) * nn ^ 2 + (623 / 72 : ℚ) * nn ^ 3 + (85 / 24 : ℚ) * nn ^ 4 + (5 / 8 : ℚ) * nn ^ 5) * (t : ℚ) ^ 2 +
        ((29 / 48 : ℚ) + (49 / 12 : ℚ) * nn + (815 / 144 : ℚ) * nn ^ 2 + (65 / 24 : ℚ) * nn ^ 3 + (55 / 144 : ℚ) * nn ^ 4) * (t : ℚ) ^ 3 +
        ((-10 / 3 : ℚ) + (-607 / 72 : ℚ) * nn + (-155 / 24 : ℚ) * nn ^ 2 + (-55 / 36 : ℚ) * nn ^ 3) * (t : ℚ) ^ 4 +
        ((61 / 24 : ℚ) + (95 / 24 : ℚ) * nn + (35 / 24 : ℚ) * nn ^ 2) * (t : ℚ) ^ 5 +
        ((-5 / 6 : ℚ) + (-5 / 8 : ℚ) * nn) * (t : ℚ) ^ 6 +
        ((5 / 48 : ℚ)) * (t : ℚ) ^ 7) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    simp only [Finset.mem_range] at ht
    have heq1 : n + n + t = 2 * n + t := by omega
    have heq2 : 3 * n - (2 * n + t) = n - t := by omega
    rw [heq1, heq2, fMid_piece3 (by omega), fOut_piece1 (by omega)]
    rw [Nat.cast_sub (by omega)]
    ring
  rw [hP1, hP2, hP3, sum_poly7, sum_poly7, sum_poly7]
  push_cast
  ring

private lemma a_recurrence (n : ℕ) (hn : 10 ≤ n) :
    (OMA.S_oeis_a242147.a n : ℚ) =
      9 * (OMA.S_oeis_a242147.a (n - 1) : ℚ) - 36 * (OMA.S_oeis_a242147.a (n - 2) : ℚ) +
      84 * (OMA.S_oeis_a242147.a (n - 3) : ℚ) - 126 * (OMA.S_oeis_a242147.a (n - 4) : ℚ) +
      126 * (OMA.S_oeis_a242147.a (n - 5) : ℚ) - 84 * (OMA.S_oeis_a242147.a (n - 6) : ℚ) +
      36 * (OMA.S_oeis_a242147.a (n - 7) : ℚ) - 9 * (OMA.S_oeis_a242147.a (n - 8) : ℚ) +
      (OMA.S_oeis_a242147.a (n - 9) : ℚ) := by
  rw [a_poly n, a_poly (n - 1), a_poly (n - 2), a_poly (n - 3), a_poly (n - 4),
      a_poly (n - 5), a_poly (n - 6), a_poly (n - 7), a_poly (n - 8), a_poly (n - 9)]
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 6 ≤ n),
      Nat.cast_sub (by omega : 7 ≤ n), Nat.cast_sub (by omega : 8 ≤ n),
      Nat.cast_sub (by omega : 9 ≤ n)]
  push_cast
  ring

open PowerSeries in
private lemma gf_proved :
    PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a242147.a n : ℚ)) *
      ((1 - X) ^ 9 : PowerSeries ℚ) =
      X * (132 + 1714 * X + 5658 * X ^ 2 + 4815 * X ^ 3 + 1309 * X ^ 4 -
        30 * X ^ 5 + 36 * X ^ 6 - 9 * X ^ 7 + X ^ 8) := by
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a242147.a n : ℚ))
  have hlhs : F * ((1 - X) ^ 9 : PowerSeries ℚ) =
      F - C 9 * (X ^ 1 * F) + C 36 * (X ^ 2 * F) - C 84 * (X ^ 3 * F) +
      C 126 * (X ^ 4 * F) - C 126 * (X ^ 5 * F) + C 84 * (X ^ 6 * F) -
      C 36 * (X ^ 7 * F) + C 9 * (X ^ 8 * F) - X ^ 9 * F := by
    simp only [map_ofNat, pow_one]
    ring
  have hrhs : (X * (132 + 1714 * X + 5658 * X ^ 2 + 4815 * X ^ 3 + 1309 * X ^ 4 -
        30 * X ^ 5 + 36 * X ^ 6 - 9 * X ^ 7 + X ^ 8) : PowerSeries ℚ) =
      C 132 * X ^ 1 + C 1714 * X ^ 2 + C 5658 * X ^ 3 + C 4815 * X ^ 4 +
      C 1309 * X ^ 5 - C 30 * X ^ 6 + C 36 * X ^ 7 - C 9 * X ^ 8 + X ^ 9 := by
    simp only [map_ofNat, pow_one]
    ring
  rw [hlhs, hrhs]
  have h1 := a_poly 1; have h2 := a_poly 2; have h3 := a_poly 3
  have h4 := a_poly 4; have h5 := a_poly 5; have h6 := a_poly 6
  have h7 := a_poly 7; have h8 := a_poly 8; have h9 := a_poly 9
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9
  ext n
  have hF : ∀ m : ℕ, PowerSeries.coeff m F = if m < 1 then 0 else (OMA.S_oeis_a242147.a m : ℚ) :=
    fun m => PowerSeries.coeff_mk m _
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, hF]
  by_cases hn10 : 10 ≤ n
  · have hrec := a_recurrence n hn10
    have c1 : 1 ≤ n := by omega
    have c2 : 2 ≤ n := by omega
    have c3 : 3 ≤ n := by omega
    have c4 : 4 ≤ n := by omega
    have c5 : 5 ≤ n := by omega
    have c6 : 6 ≤ n := by omega
    have c7 : 7 ≤ n := by omega
    have c8 : 8 ≤ n := by omega
    have c9 : 9 ≤ n := by omega
    have n0 : ¬ n < 1 := by omega
    have n1 : ¬ n - 1 < 1 := by omega
    have n2 : ¬ n - 2 < 1 := by omega
    have n3 : ¬ n - 3 < 1 := by omega
    have n4 : ¬ n - 4 < 1 := by omega
    have n5 : ¬ n - 5 < 1 := by omega
    have n6 : ¬ n - 6 < 1 := by omega
    have n7 : ¬ n - 7 < 1 := by omega
    have n8 : ¬ n - 8 < 1 := by omega
    have n9 : ¬ n - 9 < 1 := by omega
    have e1 : n ≠ 1 := by omega
    have e2 : n ≠ 2 := by omega
    have e3 : n ≠ 3 := by omega
    have e4 : n ≠ 4 := by omega
    have e5 : n ≠ 5 := by omega
    have e6 : n ≠ 6 := by omega
    have e7 : n ≠ 7 := by omega
    have e8 : n ≠ 8 := by omega
    have e9 : n ≠ 9 := by omega
    simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, n0, n1, n2, n3, n4, n5, n6, n7, n8, n9,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, ↓reduceIte, mul_zero, add_zero, sub_zero]
    linarith
  · interval_cases n <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9] <;> norm_num

private lemma main_proved :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (OMA.S_oeis_a242147.a n : ℚ)) *
        ((1 - PowerSeries.X) ^ 9 : PowerSeries ℚ) =
      PowerSeries.X * (132 + 1714 * PowerSeries.X + 5658 * PowerSeries.X ^ 2 +
        4815 * PowerSeries.X ^ 3 + 1309 * PowerSeries.X ^ 4 - 30 * PowerSeries.X ^ 5 +
        36 * PowerSeries.X ^ 6 - 9 * PowerSeries.X ^ 7 + PowerSeries.X ^ 8)) ∧
    (∀ n : ℕ, 10 ≤ n → (OMA.S_oeis_a242147.a n : ℚ) =
      9 * OMA.S_oeis_a242147.a (n - 1) - 36 * OMA.S_oeis_a242147.a (n - 2) +
      84 * OMA.S_oeis_a242147.a (n - 3) - 126 * OMA.S_oeis_a242147.a (n - 4) +
      126 * OMA.S_oeis_a242147.a (n - 5) - 84 * OMA.S_oeis_a242147.a (n - 6) +
      36 * OMA.S_oeis_a242147.a (n - 7) - 9 * OMA.S_oeis_a242147.a (n - 8) +
      OMA.S_oeis_a242147.a (n - 9)) :=
  ⟨gf_proved, a_recurrence⟩

end OMA.P_oeis_a242147

theorem OMA.solution : type_of% @OMA.S_oeis_a242147.main :=
  OMA.P_oeis_a242147.main_proved
