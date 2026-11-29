import OMAStatements.S_oeis_a246875

/-!
# Proof of OEIS A246875

We prove all four claims of Zhi-Wei Sun's conjecture for
`a(n) = (∑ k ∈ Finset.range n, C(n-1,k)^2 * C(n+k,k)^2 / C(k+2,2)) / n`:
1. Via an explicit Zeilberger creative telescoping certificate `G(n, k)`, we establish the
   exact order-2 linear recurrence
   `(n+2)(n+3)^2(2n+1) a(n+2) - 4(17n^4 + 68n^3 + 92n^2 + 48n + 9) a(n+1) + n(n-1)^2(2n+3) a(n) = 0`
   for all `n ≥ 1`, hence `ratio (n + 1) = A n - B n / ratio n`.
2. Setting `L = 17 + 12√2`, `u n = L * (2n - 3) / (2n + 6)`, and `v n = L * (2n - 1) / (2n + 8)`,
   we prove by induction that `u n < ratio n < v n` for all `n ≥ 3`. Every polynomial
   inequality reduces (after substituting `n = t + 3` and `(√2)^2 = 2`) to a polynomial in `t ≥ 0`
   with strictly positive coefficients.
3. This immediately gives `ratio n → L` (by squeeze) and `ratio n < ratio (n + 1)` for all
   `n ≥ 1` (since `f(x) = x^2 - A n * x + B n` is strictly negative at `1` and `v n`, hence on
   `(1, v n)`).
4. Finally, writing `S_log n = n * log (ratio n) - log (a n)`, we have
   `n(n+1)(n+2) (log (rootRatio n) - log (rootRatio (n+1))) = 2 S_log n - n(n+1) log(ratio(n+1)/ratio n)`.
   For `n ≥ 3`, `2 S_log n ≥ 2 S_log 3 = 2 log(134^3 / 13^4) > 8`, while
   `n(n+1) log(ratio(n+1)/ratio n) ≤ n(n+1) (A n / u n - B n / (u n)^2 - 1) < 8`, proving
   strict decrease of `rootRatio` for `n > 1`; and `0 ≤ log (rootRatio n) ≤ log L / (n + 1)`
   yields `rootRatio n → 1`.
-/

namespace OMA.S_oeis_a246875

open Filter Topology

/-! ### Part 1: Positivity and initial values -/

private noncomputable def F0 (n k : ℕ) : ℝ :=
  ((n - 1).choose k : ℝ) ^ 2 * ((n + k).choose k : ℝ) ^ 2 / ((k + 2).choose 2 : ℝ)

private lemma a_eq_sum_F0 (n : ℕ) : a n = (∑ k ∈ Finset.range n, F0 n k) / (n : ℝ) := rfl

private lemma F0_nonneg (n k : ℕ) : 0 ≤ F0 n k := by
  unfold F0
  positivity

private lemma F0_zero (n : ℕ) : F0 n 0 = 1 := by
  unfold F0
  norm_num

private lemma F0_eq_zero_of_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ k) : F0 n k = 0 := by
  unfold F0
  have hlt : n - 1 < k := by omega
  rw [Nat.choose_eq_zero_of_lt hlt]
  simp

private lemma a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rw [a_eq_sum_F0]
  have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  have hsum : 1 ≤ ∑ k ∈ Finset.range n, F0 n k := by
    calc (1 : ℝ) = F0 n 0 := (F0_zero n).symm
      _ ≤ ∑ k ∈ Finset.range n, F0 n k :=
        Finset.single_le_sum (fun k _ => F0_nonneg n k) h0mem
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  exact div_pos (by linarith) hn_pos

private lemma a_one : a 1 = 1 := by
  unfold a
  simp

private lemma a_two : a 2 = 2 := by
  unfold a
  simp [Finset.sum_range_succ]
  norm_num

private lemma a_three : a 3 = 13 := by
  unfold a
  simp [Finset.sum_range_succ]
  norm_num [Nat.choose]

private lemma a_four : a 4 = 134 := by
  unfold a
  simp [Finset.sum_range_succ]
  norm_num [Nat.choose]

private lemma ratio_one : ratio 1 = 2 := by
  unfold ratio; rw [a_two, a_one]; norm_num

private lemma ratio_two : ratio 2 = 13 / 2 := by
  unfold ratio; rw [a_three, a_two]

private lemma ratio_three : ratio 3 = 134 / 13 := by
  unfold ratio; rw [a_four, a_three]

private lemma ratio_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ratio n :=
  div_pos (a_pos (by omega)) (a_pos hn)

/-! ### Part 2: Exact order-2 recurrence via Zeilberger creative telescoping -/

private lemma choose_sub_one_real {n k : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - k) * (n.choose k : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
  by_cases hkn : k ≤ n
  · cases n with
    | zero => omega
    | succ m =>
      have hnat : (m + 1 - k) * (m + 1).choose k = (m + 1) * m.choose k := by
        have hfac' : (m + 1).choose k * (k.factorial * (m + 1 - k).factorial) = (m + 1).factorial := by
          rw [← mul_assoc]
          exact Nat.choose_mul_factorial_mul_factorial hkn
        by_cases hkm : k ≤ m
        · have hfac2 : m.choose k * (k.factorial * (m - k).factorial) = m.factorial := by
            rw [← mul_assoc]
            exact Nat.choose_mul_factorial_mul_factorial hkm
          have hsub : m + 1 - k = (m - k) + 1 := by omega
          have hstep : (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial) =
              (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by
            calc (m + 1 - k) * (m + 1).choose k * (k.factorial * (m - k).factorial)
                = (m + 1).choose k * (k.factorial * ((m - k + 1) * (m - k).factorial)) := by
                  rw [hsub]; ring
              _ = (m + 1).choose k * (k.factorial * (m + 1 - k).factorial) := by
                  rw [← hsub, hsub, ← Nat.factorial_succ]
              _ = (m + 1).factorial := hfac'
              _ = (m + 1) * m.factorial := Nat.factorial_succ m
              _ = (m + 1) * (m.choose k * (k.factorial * (m - k).factorial)) := by rw [← hfac2]
              _ = (m + 1) * m.choose k * (k.factorial * (m - k).factorial) := by ring
          have hpos : 0 < k.factorial * (m - k).factorial :=
            Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos _)
          exact Nat.eq_of_mul_eq_mul_right hpos hstep
        · have hkeq : k = m + 1 := by omega
          subst hkeq
          simp
      have hcast : (((m + 1 - k : ℕ) : ℝ)) * ((m + 1).choose k : ℝ) =
          (((m + 1 : ℕ) : ℝ)) * (m.choose k : ℝ) := by exact_mod_cast hnat
      have hsubcast : ((m + 1 - k : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub hkn]
      simpa [Nat.add_sub_cancel, hsubcast] using hcast
  · have hlt1 : n < k := by omega
    have hlt2 : n - 1 < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma choose_succ_k_real (m k : ℕ) :
    ((k : ℝ) + 1) * (m.choose (k + 1) : ℝ) = ((m : ℝ) - k) * (m.choose k : ℝ) := by
  by_cases hkm : k ≤ m
  · have hnat : (k + 1) * m.choose (k + 1) = (m - k) * m.choose k := by
      have h := Nat.choose_succ_right_eq m k
      linarith
    have hcast : (((k + 1 : ℕ) : ℝ)) * (m.choose (k + 1) : ℝ) =
        (((m - k : ℕ) : ℝ)) * (m.choose k : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub hkm, Nat.cast_add, Nat.cast_one] at hcast
    exact hcast
  · have hlt1 : m < k + 1 := by omega
    have hlt2 : m < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

private lemma choose_add_left_real (m k : ℕ) :
    ((m : ℝ) + 1) * ((m + 1 + k).choose k : ℝ) = ((m : ℝ) + 1 + k) * ((m + k).choose k : ℝ) := by
  have h := choose_sub_one_real (n := m + 1 + k) (k := k) (by omega)
  have hsub : m + 1 + k - 1 = m + k := by omega
  rw [hsub] at h
  push_cast at h ⊢
  linarith

private lemma choose_add_both_real (m k : ℕ) :
    ((k : ℝ) + 1) * ((m + 1 + k).choose (k + 1) : ℝ) =
      ((m : ℝ) + 1 + k) * ((m + k).choose k : ℝ) := by
  have hnat : (k + 1) * (m + 1 + k).choose (k + 1) = (m + 1 + k) * (m + k).choose k := by
    have h := Nat.add_one_mul_choose_eq (m + k) k
    have heq : m + k + 1 = m + 1 + k := by omega
    rw [heq] at h
    linarith
  have hcast : (((k + 1 : ℕ) : ℝ)) * ((m + 1 + k).choose (k + 1) : ℝ) =
      (((m + 1 + k : ℕ) : ℝ)) * ((m + k).choose k : ℝ) := by exact_mod_cast hnat
  push_cast at hcast ⊢
  exact hcast

private lemma choose_two_real (k : ℕ) :
    ((k + 2).choose 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 := by
  have hnat : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
    rw [Nat.choose_two_right]
    have heven : 2 ∣ (k + 2) * (k + 1) := by
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 3) * (m + 1), by ring⟩
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    exact Nat.mul_div_cancel' heven
  have hcast : (2 : ℝ) * ((k + 2).choose 2 : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
    have := congrArg (Nat.cast (R := ℝ)) hnat
    push_cast at this
    exact this
  linarith

private def Qpoly (n k : ℝ) : ℝ :=
  k * ((24 + 160 * n + 48 * n ^ 2 - 1568 * n ^ 3 - 4360 * n ^ 4 - 5248 * n ^ 5 -
        3264 * n ^ 6 - 1024 * n ^ 7 - 128 * n ^ 8) +
    k * ((-36 - 192 * n - 592 * n ^ 2 - 1520 * n ^ 3 - 2684 * n ^ 4 - 2816 * n ^ 5 -
          1664 * n ^ 6 - 512 * n ^ 7 - 64 * n ^ 8) +
      k * ((-24 * n + 68 * n ^ 2 + 464 * n ^ 3 + 596 * n ^ 4 + 288 * n ^ 5 + 48 * n ^ 6) +
        k * (12 + 56 * n + 188 * n ^ 2 + 416 * n ^ 3 + 424 * n ^ 4 + 192 * n ^ 5 + 32 * n ^ 6))))

private noncomputable def Gcert (n k : ℕ) : ℝ :=
  Qpoly n k * (k : ℝ) ^ 2 * F0 (n + 2) k /
    (((n : ℝ) + 2 + k) ^ 2 * ((n : ℝ) + 1 + k) ^ 2 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2)

private lemma Gcert_zero (n : ℕ) : Gcert n 0 = 0 := by
  unfold Gcert
  simp

private lemma Gcert_top (n : ℕ) : Gcert n (n + 2) = 0 := by
  unfold Gcert
  rw [F0_eq_zero_of_ge (by omega) le_rfl]
  simp

private lemma zeilberger_step (n k : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) * ((n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) * F0 (n + 2) k +
      (-4 * (17 * (n : ℝ) ^ 4 + 68 * (n : ℝ) ^ 3 + 92 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 9)) *
        F0 (n + 1) k +
      ((n : ℝ) + 1) * ((n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 3) * F0 n k =
    Gcert n (k + 1) - Gcert n k := by
  set x : ℝ := (n : ℝ)
  set y : ℝ := (k : ℝ)
  have hx : 0 < x := by dsimp only [x]; exact_mod_cast (by omega : 0 < n)
  have hx1 : 0 < x + 1 := by linarith
  have hx2 : 0 < x + 2 := by linarith
  have hy0 : 0 ≤ y := Nat.cast_nonneg k
  have hy1 : 0 < y + 1 := by linarith
  have hy2 : 0 < y + 2 := by linarith
  have hy3 : 0 < y + 3 := by linarith
  have hxy1 : 0 < x + 1 + y := by linarith
  have hxy2 : 0 < x + 2 + y := by linarith
  have hxy3 : 0 < x + 3 + y := by linarith
  set C1 : ℝ := ((n + 1).choose k : ℝ)
  set C2 : ℝ := ((n + 2 + k).choose k : ℝ)
  set M : ℝ := C1 ^ 2 * C2 ^ 2
  -- Express every binomial factor in terms of C1 and C2
  have hCn : (n.choose k : ℝ) = (x + 1 - y) / (x + 1) * C1 := by
    have h := choose_sub_one_real (n := n + 1) (k := k) (by omega)
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub] at h
    push_cast at h
    have hne : x + 1 ≠ 0 := ne_of_gt hx1
    field_simp [hne]
    linarith
  have hCn1 : ((n - 1).choose k : ℝ) = (x - y) * (x + 1 - y) / (x * (x + 1)) * C1 := by
    have h := choose_sub_one_real (n := n) (k := k) hn
    have hne : x ≠ 0 := ne_of_gt hx
    have hne1 : x + 1 ≠ 0 := ne_of_gt hx1
    rw [hCn] at h
    field_simp [hne, hne1] at h ⊢
    linarith
  have hC1_succ : ((n + 1).choose (k + 1) : ℝ) = (x + 1 - y) / (y + 1) * C1 := by
    have h := choose_succ_k_real (n + 1) k
    push_cast at h
    have hne : y + 1 ≠ 0 := ne_of_gt hy1
    field_simp [hne]
    linarith
  have hD1 : ((n + 1 + k).choose k : ℝ) = (x + 2) / (x + 2 + y) * C2 := by
    have h := choose_add_left_real (n + 1) k
    have heq : n + 1 + 1 + k = n + 2 + k := by omega
    rw [heq] at h
    push_cast at h
    have hne : x + 2 + y ≠ 0 := ne_of_gt hxy2
    field_simp [hne]
    linarith
  have hD0 : ((n + k).choose k : ℝ) = (x + 1) * (x + 2) / ((x + 1 + y) * (x + 2 + y)) * C2 := by
    have h := choose_add_left_real n k
    rw [hD1] at h
    have hne1 : x + 1 + y ≠ 0 := ne_of_gt hxy1
    have hne2 : x + 2 + y ≠ 0 := ne_of_gt hxy2
    field_simp [hne1, hne2] at h ⊢
    linarith
  have hD2_succ : ((n + 2 + (k + 1)).choose (k + 1) : ℝ) = (x + 3 + y) / (y + 1) * C2 := by
    have h := choose_add_both_real (n + 2) k
    have heq : n + 2 + 1 + k = n + 2 + (k + 1) := by omega
    rw [heq] at h
    push_cast at h
    have hne : y + 1 ≠ 0 := ne_of_gt hy1
    field_simp [hne]
    linarith
  -- Express F0(n+2, k), F0(n+1, k), F0(n, k), Gcert(n, k), Gcert(n, k+1) in terms of M
  have hF2 : F0 (n + 2) k = 2 / ((y + 1) * (y + 2)) * M := by
    unfold F0
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, choose_two_real]
    have h1 : y + 1 ≠ 0 := ne_of_gt hy1
    have h2 : y + 2 ≠ 0 := ne_of_gt hy2
    change C1 ^ 2 * C2 ^ 2 / ((y + 2) * (y + 1) / 2) = 2 / ((y + 1) * (y + 2)) * (C1 ^ 2 * C2 ^ 2)
    field_simp [h1, h2]
  have hF1 : F0 (n + 1) k =
      (x + 1 - y) ^ 2 * (x + 2) ^ 2 / ((x + 1) ^ 2 * (x + 2 + y) ^ 2) *
        (2 / ((y + 1) * (y + 2))) * M := by
    unfold F0
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub, hCn, hD1, choose_two_real]
    have h1 : x + 1 ≠ 0 := ne_of_gt hx1
    have h2 : x + 2 + y ≠ 0 := ne_of_gt hxy2
    have h3 : y + 1 ≠ 0 := ne_of_gt hy1
    have h4 : y + 2 ≠ 0 := ne_of_gt hy2
    change (((x + 1 - y) / (x + 1) * C1) ^ 2 * ((x + 2) / (x + 2 + y) * C2) ^ 2) /
        ((y + 2) * (y + 1) / 2) = _
    dsimp only [M]
    field_simp [h1, h2, h3, h4]
  have hF0 : F0 n k =
      (x - y) ^ 2 * (x + 1 - y) ^ 2 * (x + 2) ^ 2 /
        (x ^ 2 * (x + 1 + y) ^ 2 * (x + 2 + y) ^ 2) *
        (2 / ((y + 1) * (y + 2))) * M := by
    unfold F0
    rw [hCn1, hD0, choose_two_real]
    have h0 : x ≠ 0 := ne_of_gt hx
    have h1 : x + 1 ≠ 0 := ne_of_gt hx1
    have h2 : x + 1 + y ≠ 0 := ne_of_gt hxy1
    have h3 : x + 2 + y ≠ 0 := ne_of_gt hxy2
    have h4 : y + 1 ≠ 0 := ne_of_gt hy1
    have h5 : y + 2 ≠ 0 := ne_of_gt hy2
    change (((x - y) * (x + 1 - y) / (x * (x + 1)) * C1) ^ 2 *
        ((x + 1) * (x + 2) / ((x + 1 + y) * (x + 2 + y)) * C2) ^ 2) /
        ((y + 2) * (y + 1) / 2) = _
    dsimp only [M]
    field_simp [h0, h1, h2, h3, h4, h5]
  have hGk : Gcert n k =
      Qpoly x y * y ^ 2 /
        ((x + 2 + y) ^ 2 * (x + 1 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2) *
        (2 / ((y + 1) * (y + 2))) * M := by
    unfold Gcert
    rw [hF2]
    change Qpoly x y * y ^ 2 * (2 / ((y + 1) * (y + 2)) * M) /
        ((x + 2 + y) ^ 2 * (x + 1 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2) = _
    ring
  have hGk1 : Gcert n (k + 1) =
      Qpoly x (y + 1) * (x + 1 - y) ^ 2 /
        ((x + 2 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2 * (y + 1) ^ 2) *
        (2 / ((y + 2) * (y + 3))) * M := by
    unfold Gcert F0
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub, hC1_succ, hD2_succ, choose_two_real (k + 1)]
    have h0 : x ≠ 0 := ne_of_gt hx
    have h1 : x + 1 ≠ 0 := ne_of_gt hx1
    have h2 : x + 2 + y ≠ 0 := ne_of_gt hxy2
    have h3 : x + 3 + y ≠ 0 := ne_of_gt hxy3
    have h4 : y + 1 ≠ 0 := ne_of_gt hy1
    have h5 : y + 2 ≠ 0 := ne_of_gt hy2
    have h6 : y + 3 ≠ 0 := ne_of_gt hy3
    have hcast : ((k + 1 : ℕ) : ℝ) = y + 1 := by push_cast; rfl
    rw [hcast]
    have hring1 : x + 2 + (y + 1) = x + 3 + y := by ring
    have hring2 : x + 1 + (y + 1) = x + 2 + y := by ring
    have hring3 : y + 1 + 2 = y + 3 := by ring
    have hring4 : y + 1 + 1 = y + 2 := by ring
    change Qpoly x (y + 1) * (y + 1) ^ 2 *
        (((x + 1 - y) / (y + 1) * C1) ^ 2 * ((x + 3 + y) / (y + 1) * C2) ^ 2 /
          ((y + 1 + 2) * (y + 1 + 1) / 2)) /
        ((x + 2 + (y + 1)) ^ 2 * (x + 1 + (y + 1)) ^ 2 * x ^ 2 * (x + 1) ^ 2) = _
    rw [hring1, hring2, hring3, hring4]
    dsimp only [M]
    field_simp [h0, h1, h2, h3, h4, h5, h6]
  rw [hF2, hF1, hF0, hGk, hGk1]
  change (x + 1) * (x + 3) ^ 2 * (2 * x + 1) * (2 / ((y + 1) * (y + 2)) * M) +
      (-4 * (17 * x ^ 4 + 68 * x ^ 3 + 92 * x ^ 2 + 48 * x + 9)) *
        ((x + 1 - y) ^ 2 * (x + 2) ^ 2 / ((x + 1) ^ 2 * (x + 2 + y) ^ 2) *
          (2 / ((y + 1) * (y + 2))) * M) +
      (x + 1) * (x - 1) ^ 2 * (2 * x + 3) *
        ((x - y) ^ 2 * (x + 1 - y) ^ 2 * (x + 2) ^ 2 /
          (x ^ 2 * (x + 1 + y) ^ 2 * (x + 2 + y) ^ 2) *
          (2 / ((y + 1) * (y + 2))) * M) =
    Qpoly x (y + 1) * (x + 1 - y) ^ 2 /
        ((x + 2 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2 * (y + 1) ^ 2) *
        (2 / ((y + 2) * (y + 3))) * M -
      Qpoly x y * y ^ 2 /
        ((x + 2 + y) ^ 2 * (x + 1 + y) ^ 2 * x ^ 2 * (x + 1) ^ 2) *
        (2 / ((y + 1) * (y + 2))) * M
  -- Factor out M and clear positive denominators
  have h0 : x ≠ 0 := ne_of_gt hx
  have h1 : x + 1 ≠ 0 := ne_of_gt hx1
  have h2 : x + 1 + y ≠ 0 := ne_of_gt hxy1
  have h3 : x + 2 + y ≠ 0 := ne_of_gt hxy2
  have h4 : y + 1 ≠ 0 := ne_of_gt hy1
  have h5 : y + 2 ≠ 0 := ne_of_gt hy2
  have h6 : y + 3 ≠ 0 := ne_of_gt hy3
  unfold Qpoly
  field_simp [h0, h1, h2, h3, h4, h5, h6]
  ring

private lemma a_recurrence (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 2) * ((n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) * a (n + 2) -
      4 * (17 * (n : ℝ) ^ 4 + 68 * (n : ℝ) ^ 3 + 92 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 9) * a (n + 1) +
      (n : ℝ) * ((n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 3) * a n = 0 := by
  have htel :
      ∑ k ∈ Finset.range (n + 2),
        (((n : ℝ) + 1) * ((n : ℝ) + 3) ^ 2 * (2 * (n : ℝ) + 1) * F0 (n + 2) k +
          (-4 * (17 * (n : ℝ) ^ 4 + 68 * (n : ℝ) ^ 3 + 92 * (n : ℝ) ^ 2 + 48 * (n : ℝ) + 9)) *
            F0 (n + 1) k +
          ((n : ℝ) + 1) * ((n : ℝ) - 1) ^ 2 * (2 * (n : ℝ) + 3) * F0 n k) = 0 := by
    calc _ = ∑ k ∈ Finset.range (n + 2), (Gcert n (k + 1) - Gcert n k) := by
          refine Finset.sum_congr rfl (fun k _ => zeilberger_step n k hn)
      _ = Gcert n (n + 2) - Gcert n 0 := Finset.sum_range_sub (Gcert n) (n + 2)
      _ = 0 := by rw [Gcert_top, Gcert_zero, sub_self]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at htel
  have hS2 : ∑ k ∈ Finset.range (n + 2), F0 (n + 2) k = ((n : ℝ) + 2) * a (n + 2) := by
    rw [a_eq_sum_F0]
    have hne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]
  have hS1 : ∑ k ∈ Finset.range (n + 2), F0 (n + 1) k = ((n : ℝ) + 1) * a (n + 1) := by
    rw [Finset.sum_range_succ, F0_eq_zero_of_ge (by omega) le_rfl, add_zero, a_eq_sum_F0]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]
  have hS0 : ∑ k ∈ Finset.range (n + 2), F0 n k = (n : ℝ) * a n := by
    rw [Finset.sum_range_succ, F0_eq_zero_of_ge hn (by omega), add_zero,
      Finset.sum_range_succ, F0_eq_zero_of_ge hn le_rfl, add_zero, a_eq_sum_F0]
    have hne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    field_simp [hne]
  rw [hS2, hS1, hS0] at htel
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn1
  linarith

/-! ### Part 3: Ratio recurrence and degree-1 sandwich bounds -/

private def Dpoly (x : ℝ) : ℝ := (x + 2) * (x + 3) ^ 2 * (2 * x + 1)
private def ANpoly (x : ℝ) : ℝ := 4 * (17 * x ^ 4 + 68 * x ^ 3 + 92 * x ^ 2 + 48 * x + 9)
private def BNpoly (x : ℝ) : ℝ := x * (x - 1) ^ 2 * (2 * x + 3)

private noncomputable def Afun (n : ℕ) : ℝ := ANpoly n / Dpoly n
private noncomputable def Bfun (n : ℕ) : ℝ := BNpoly n / Dpoly n

private lemma Dpoly_pos {x : ℝ} (hx : 0 ≤ x) : 0 < Dpoly x := by
  unfold Dpoly; positivity

private lemma Bfun_nonneg (n : ℕ) : 0 ≤ Bfun n := by
  unfold Bfun BNpoly
  exact div_nonneg (by positivity) (le_of_lt (Dpoly_pos (Nat.cast_nonneg n)))

private lemma ratio_recurrence {n : ℕ} (hn : 1 ≤ n) :
    ratio (n + 1) = Afun n - Bfun n / ratio n := by
  have hrec := a_recurrence n hn
  have hD : Dpoly n ≠ 0 := ne_of_gt (Dpoly_pos (Nat.cast_nonneg n))
  have ha0 : a n ≠ 0 := ne_of_gt (a_pos hn)
  have ha1 : a (n + 1) ≠ 0 := ne_of_gt (a_pos (by omega))
  unfold Dpoly at hD
  unfold ratio Afun Bfun Dpoly ANpoly BNpoly
  field_simp [hD, ha0, ha1]
  linarith

private noncomputable def Lval : ℝ := 17 + 12 * Real.sqrt 2

private lemma Lval_pos : 0 < Lval := by
  unfold Lval; positivity

private noncomputable def uBound (n : ℕ) : ℝ :=
  Lval * (2 * (n : ℝ) - 3) / (2 * (n : ℝ) + 6)

private noncomputable def vBound (n : ℕ) : ℝ :=
  Lval * (2 * (n : ℝ) - 1) / (2 * (n : ℝ) + 8)

private lemma uBound_pos {n : ℕ} (hn : 3 ≤ n) : 0 < uBound n := by
  unfold uBound
  have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < Lval := Lval_pos
  have h2 : 0 < 2 * (n : ℝ) - 3 := by linarith
  have h3 : 0 < 2 * (n : ℝ) + 6 := by linarith
  positivity

private lemma vBound_pos {n : ℕ} (hn : 3 ≤ n) : 0 < vBound n := by
  unfold vBound
  have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < Lval := Lval_pos
  have h2 : 0 < 2 * (n : ℝ) - 1 := by linarith
  have h3 : 0 < 2 * (n : ℝ) + 8 := by linarith
  positivity

private lemma uBound_three_lt : uBound 3 < ratio 3 := by
  rw [ratio_three]
  unfold uBound Lval
  have hsq : Real.sqrt 2 < (315 : ℝ) / 156 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

private lemma ratio_three_lt_vBound : ratio 3 < vBound 3 := by
  rw [ratio_three]
  unfold vBound Lval
  have hsq : (771 : ℝ) / 780 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

private lemma uBound_step {n : ℕ} (hn : 3 ≤ n) :
    uBound (n + 1) < Afun n - Bfun n / uBound n := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < Dpoly x := Dpoly_pos (by linarith)
  have hL : 0 < Lval := Lval_pos
  have hUN : 0 < 2 * x - 3 := by linarith
  have hUD : 0 < 2 * x + 6 := by linarith
  have hUD1 : 0 < 2 * (x + 1) + 6 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly :
      0 < ANpoly x * Lval * (2 * x - 3) * (2 * (x + 1) + 6) -
        BNpoly x * (2 * x + 6) * (2 * (x + 1) + 6) -
        Dpoly x * Lval ^ 2 * (2 * x - 3) * (2 * (x + 1) - 3) := by
    have heq :
        ANpoly x * Lval * (2 * x - 3) * (2 * (x + 1) + 6) -
          BNpoly x * (2 * x + 6) * (2 * (x + 1) + 6) -
          Dpoly x * Lval ^ 2 * (2 * x - 3) * (2 * (x + 1) - 3) =
        (1054620 + 743904 * Real.sqrt 2) +
          (1299240 + 915840 * Real.sqrt 2) * t +
          (497727 + 350568 * Real.sqrt 2) * t ^ 2 +
          (71541 + 50328 * Real.sqrt 2) * t ^ 3 +
          (3078 + 2160 * Real.sqrt 2) * t ^ 4 := by
      unfold ANpoly BNpoly Dpoly Lval
      rw [hx]
      linear_combination
        (-144 * (t + 5) * (t + 6) ^ 2 * (2 * t + 7) * (2 * t + 3) * (2 * t + 5)) * hsq
    rw [heq]
    positivity
  unfold uBound Afun Bfun
  push_cast
  change Lval * (2 * (x + 1) - 3) / (2 * (x + 1) + 6) <
    ANpoly x / Dpoly x - BNpoly x / Dpoly x / (Lval * (2 * x - 3) / (2 * x + 6))
  rw [← sub_pos]
  have hdenom : 0 < Dpoly x * Lval * (2 * x - 3) * (2 * (x + 1) + 6) := by positivity
  have hrew :
      ANpoly x / Dpoly x - BNpoly x / Dpoly x / (Lval * (2 * x - 3) / (2 * x + 6)) -
        Lval * (2 * (x + 1) - 3) / (2 * (x + 1) + 6) =
      (ANpoly x * Lval * (2 * x - 3) * (2 * (x + 1) + 6) -
        BNpoly x * (2 * x + 6) * (2 * (x + 1) + 6) -
        Dpoly x * Lval ^ 2 * (2 * x - 3) * (2 * (x + 1) - 3)) /
        (Dpoly x * Lval * (2 * x - 3) * (2 * (x + 1) + 6)) := by
    field_simp [ne_of_gt hD, ne_of_gt hL, ne_of_gt hUN, ne_of_gt hUD, ne_of_gt hUD1]
  rw [hrew]
  exact div_pos hpoly hdenom

private lemma vBound_step {n : ℕ} (hn : 3 ≤ n) :
    Afun n - Bfun n / vBound n < vBound (n + 1) := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < Dpoly x := Dpoly_pos (by linarith)
  have hL : 0 < Lval := Lval_pos
  have hVN : 0 < 2 * x - 1 := by linarith
  have hVD : 0 < 2 * x + 8 := by linarith
  have hVD1 : 0 < 2 * (x + 1) + 8 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly :
      0 < Dpoly x * Lval ^ 2 * (2 * x - 1) * (2 * (x + 1) - 1) -
        ANpoly x * Lval * (2 * x - 1) * (2 * (x + 1) + 8) +
        BNpoly x * (2 * x + 8) * (2 * (x + 1) + 8) := by
    have heq :
        Dpoly x * Lval ^ 2 * (2 * x - 1) * (2 * (x + 1) - 1) -
          ANpoly x * Lval * (2 * x - 1) * (2 * (x + 1) + 8) +
          BNpoly x * (2 * x + 8) * (2 * (x + 1) + 8) =
        (2654532 + 1887840 * Real.sqrt 2) +
          (3116088 + 2215296 * Real.sqrt 2) * t +
          (1346373 + 956664 * Real.sqrt 2) * t ^ 2 +
          (254007 + 180360 * Real.sqrt 2) * t ^ 3 +
          (17658 + 12528 * Real.sqrt 2) * t ^ 4 := by
      unfold ANpoly BNpoly Dpoly Lval
      rw [hx]
      linear_combination
        (144 * (t + 5) * (t + 6) ^ 2 * (2 * t + 7) * (2 * t + 5) * (2 * t + 7)) * hsq
    rw [heq]
    positivity
  unfold vBound Afun Bfun
  push_cast
  change ANpoly x / Dpoly x - BNpoly x / Dpoly x / (Lval * (2 * x - 1) / (2 * x + 8)) <
    Lval * (2 * (x + 1) - 1) / (2 * (x + 1) + 8)
  rw [← sub_pos]
  have hdenom : 0 < Dpoly x * Lval * (2 * x - 1) * (2 * (x + 1) + 8) := by positivity
  have hrew :
      Lval * (2 * (x + 1) - 1) / (2 * (x + 1) + 8) -
        (ANpoly x / Dpoly x - BNpoly x / Dpoly x / (Lval * (2 * x - 1) / (2 * x + 8))) =
      (Dpoly x * Lval ^ 2 * (2 * x - 1) * (2 * (x + 1) - 1) -
        ANpoly x * Lval * (2 * x - 1) * (2 * (x + 1) + 8) +
        BNpoly x * (2 * x + 8) * (2 * (x + 1) + 8)) /
        (Dpoly x * Lval * (2 * x - 1) * (2 * (x + 1) + 8)) := by
    field_simp [ne_of_gt hD, ne_of_gt hL, ne_of_gt hVN, ne_of_gt hVD, ne_of_gt hVD1]
    ring
  rw [hrew]
  exact div_pos hpoly hdenom

private lemma ratio_sandwich {n : ℕ} (hn : 3 ≤ n) : uBound n < ratio n ∧ ratio n < vBound n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨uBound_three_lt, ratio_three_lt_vBound⟩
  | succ k hk ih =>
    have hrec := ratio_recurrence (n := k) (by omega)
    have hu_pos : 0 < uBound k := uBound_pos hk
    have hr_pos : 0 < ratio k := lt_trans hu_pos ih.1
    have hv_pos : 0 < vBound k := lt_trans hr_pos ih.2
    have hB : 0 ≤ Bfun k := Bfun_nonneg k
    have hlo : Bfun k / ratio k ≤ Bfun k / uBound k :=
      div_le_div_of_nonneg_left hB hu_pos (le_of_lt ih.1)
    have hhi : Bfun k / vBound k ≤ Bfun k / ratio k :=
      div_le_div_of_nonneg_left hB hr_pos (le_of_lt ih.2)
    refine ⟨?_, ?_⟩
    · calc uBound (k + 1) < Afun k - Bfun k / uBound k := uBound_step hk
        _ ≤ Afun k - Bfun k / ratio k := by linarith
        _ = ratio (k + 1) := hrec.symm
    · calc ratio (k + 1) = Afun k - Bfun k / ratio k := hrec
        _ ≤ Afun k - Bfun k / vBound k := by linarith
        _ < vBound (k + 1) := vBound_step hk

/-! ### Part 4: Claim 1 (strict increase of `ratio`) and Claim 2 (`ratio → 17 + 12√2`) -/

private lemma vBound_quad_neg {n : ℕ} (hn : 3 ≤ n) :
    vBound n ^ 2 - Afun n * vBound n + Bfun n < 0 := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < Dpoly x := Dpoly_pos (by linarith)
  have hVD : 0 < 2 * x + 8 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly :
      0 < ANpoly x * Lval * (2 * x - 1) * (2 * x + 8) -
        BNpoly x * (2 * x + 8) ^ 2 -
        Dpoly x * Lval ^ 2 * (2 * x - 1) ^ 2 := by
    have heq :
        ANpoly x * Lval * (2 * x - 1) * (2 * x + 8) -
          BNpoly x * (2 * x + 8) ^ 2 -
          Dpoly x * Lval ^ 2 * (2 * x - 1) ^ 2 =
        (1766772 + 1239840 * Real.sqrt 2) +
          (1706040 + 1195776 * Real.sqrt 2) * t +
          (568341 + 397656 * Real.sqrt 2) * t ^ 2 +
          (75231 + 52488 * Real.sqrt 2) * t ^ 3 +
          (3114 + 2160 * Real.sqrt 2) * t ^ 4 := by
      unfold ANpoly BNpoly Dpoly Lval
      rw [hx]
      linear_combination
        (-144 * (t + 5) * (t + 6) ^ 2 * (2 * t + 7) * (2 * t + 5) ^ 2) * hsq
    rw [heq]
    positivity
  unfold vBound Afun Bfun
  change (Lval * (2 * x - 1) / (2 * x + 8)) ^ 2 -
      ANpoly x / Dpoly x * (Lval * (2 * x - 1) / (2 * x + 8)) + BNpoly x / Dpoly x < 0
  have hdenom : 0 < Dpoly x * (2 * x + 8) ^ 2 := by positivity
  have hrew :
      (Lval * (2 * x - 1) / (2 * x + 8)) ^ 2 -
        ANpoly x / Dpoly x * (Lval * (2 * x - 1) / (2 * x + 8)) + BNpoly x / Dpoly x =
      -(ANpoly x * Lval * (2 * x - 1) * (2 * x + 8) -
        BNpoly x * (2 * x + 8) ^ 2 -
        Dpoly x * Lval ^ 2 * (2 * x - 1) ^ 2) / (Dpoly x * (2 * x + 8) ^ 2) := by
    field_simp [ne_of_gt hD, ne_of_gt hVD]
    ring
  rw [hrew]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hpoly) hdenom

private lemma one_quad_neg {n : ℕ} (hn : 3 ≤ n) :
    (1 : ℝ) ^ 2 - Afun n * 1 + Bfun n < 0 := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < Dpoly x := Dpoly_pos (by linarith)
  unfold Afun Bfun
  change 1 ^ 2 - ANpoly x / Dpoly x * 1 + BNpoly x / Dpoly x < 0
  rw [show (1 : ℝ) ^ 2 - ANpoly x / Dpoly x * 1 + BNpoly x / Dpoly x =
      -(ANpoly x - Dpoly x - BNpoly x) / Dpoly x by field_simp [ne_of_gt hD]; ring]
  apply div_neg_of_neg_of_pos _ hD
  rw [neg_lt_zero]
  unfold ANpoly Dpoly BNpoly
  rw [hx]
  have heq :
      4 * (17 * (t + 3) ^ 4 + 68 * (t + 3) ^ 3 + 92 * (t + 3) ^ 2 + 48 * (t + 3) + 9) -
        (t + 3 + 2) * (t + 3 + 3) ^ 2 * (2 * (t + 3) + 1) -
        (t + 3) * (t + 3 - 1) ^ 2 * (2 * (t + 3) + 3) =
      15408 + 15888 * t + 6082 * t ^ 2 + 1024 * t ^ 3 + 64 * t ^ 4 := by ring
  rw [heq]
  positivity

private lemma uBound_gt_one {n : ℕ} (hn : 3 ≤ n) : 1 < uBound n := by
  unfold uBound Lval
  have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < 2 * (n : ℝ) + 6 := by linarith
  rw [one_lt_div hden]
  have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
  nlinarith

private lemma ratio_strict_inc (n : ℕ) (hn : 0 < n) : ratio n < ratio (n + 1) := by
  match n with
  | 0 => omega
  | 1 => rw [ratio_one, ratio_two]; norm_num
  | 2 => rw [ratio_two, ratio_three]; norm_num
  | n + 3 =>
    have hm : 3 ≤ n + 3 := by omega
    have hsw := ratio_sandwich hm
    have hr1 : 1 < ratio (n + 3) := lt_trans (uBound_gt_one hm) hsw.1
    have hrv : ratio (n + 3) < vBound (n + 3) := hsw.2
    have hf1 : (1 : ℝ) ^ 2 - Afun (n + 3) * 1 + Bfun (n + 3) < 0 := one_quad_neg hm
    have hfv : vBound (n + 3) ^ 2 - Afun (n + 3) * vBound (n + 3) + Bfun (n + 3) < 0 :=
      vBound_quad_neg hm
    set r := ratio (n + 3)
    set v := vBound (n + 3)
    set A := Afun (n + 3)
    set B := Bfun (n + 3)
    have hconv : (v - 1) * (r ^ 2 - A * r + B) =
        (v - r) * (1 ^ 2 - A * 1 + B) + (r - 1) * (v ^ 2 - A * v + B) -
        (v - r) * (r - 1) * (v - 1) := by ring
    have hmul_neg : (v - 1) * (r ^ 2 - A * r + B) < 0 := by
      rw [hconv]
      have h1 : (v - r) * (1 ^ 2 - A * 1 + B) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hf1
      have h2 : (r - 1) * (v ^ 2 - A * v + B) < 0 :=
        mul_neg_of_pos_of_neg (by linarith) hfv
      have h3 : 0 < (v - r) * (r - 1) * (v - 1) := by
        have hv1 : 0 < v - 1 := by linarith
        have hvr : 0 < v - r := by linarith
        have hr1' : 0 < r - 1 := by linarith
        positivity
      linarith
    have hfr : r ^ 2 - A * r + B < 0 := by
      have hv1 : 0 < v - 1 := by linarith
      nlinarith
    have hrpos : 0 < r := by linarith
    have hrec := ratio_recurrence (n := n + 3) (by omega)
    rw [hrec]
    change r < A - B / r
    rw [lt_sub_iff_add_lt, ← sub_pos]
    have hrew : A - (r + B / r) = -(r ^ 2 - A * r + B) / r := by
      field_simp [ne_of_gt hrpos]; ring
    rw [hrew]
    exact div_pos (by linarith) hrpos

private lemma tendsto_uBound : Tendsto uBound atTop (nhds Lval) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 6)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + 6) atTop atTop :=
      Tendsto.atTop_add (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hlim : Tendsto (fun n : ℕ => Lval * (1 - 9 * (1 / (2 * (n : ℝ) + 6)))) atTop
      (nhds (Lval * (1 - 9 * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))
  simp only [mul_zero, sub_zero, mul_one] at hlim
  refine hlim.congr (fun n => ?_)
  unfold uBound
  have hden : (2 : ℝ) * (n : ℝ) + 6 ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma tendsto_vBound : Tendsto vBound atTop (nhds Lval) := by
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 8)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℝ) * (n : ℝ) + 8) atTop atTop :=
      Tendsto.atTop_add (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop)
        tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  have hlim : Tendsto (fun n : ℕ => Lval * (1 - 9 * (1 / (2 * (n : ℝ) + 8)))) atTop
      (nhds (Lval * (1 - 9 * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv))
  simp only [mul_zero, sub_zero, mul_one] at hlim
  refine hlim.congr (fun n => ?_)
  unfold vBound
  have hden : (2 : ℝ) * (n : ℝ) + 8 ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma ratio_tendsto : Tendsto ratio atTop (nhds (17 + 12 * Real.sqrt 2)) := by
  change Tendsto ratio atTop (nhds Lval)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_uBound tendsto_vBound ?_ ?_
  · rw [eventually_atTop]
    exact ⟨3, fun n hn => le_of_lt (ratio_sandwich hn).1⟩
  · rw [eventually_atTop]
    exact ⟨3, fun n hn => le_of_lt (ratio_sandwich hn).2⟩

/-! ### Part 5: Claim 3 (strict decrease of `rootRatio`) and Claim 4 (`rootRatio → 1`) -/

private lemma rootRatio_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rootRatio n := by
  unfold rootRatio
  exact div_pos (Real.rpow_pos_of_pos (a_pos (by omega)) _) (Real.rpow_pos_of_pos (a_pos hn) _)

private noncomputable def Slog (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log (ratio n) - Real.log (a n)

private lemma log_rootRatio_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.log (rootRatio n) = Slog n / ((n : ℝ) * ((n : ℝ) + 1)) := by
  unfold rootRatio Slog ratio
  have ha0 : 0 < a n := a_pos hn
  have ha1 : 0 < a (n + 1) := a_pos (by omega)
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos ha1 _)) (ne_of_gt (Real.rpow_pos_of_pos ha0 _)),
    Real.log_rpow ha1, Real.log_rpow ha0, Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)]
  field_simp [hn0, hn1]
  ring

private lemma Slog_step {n : ℕ} (hn : 1 ≤ n) :
    Slog (n + 1) - Slog n = ((n : ℝ) + 1) * (Real.log (ratio (n + 1)) - Real.log (ratio n)) := by
  unfold Slog
  have hlog : Real.log (a (n + 1)) = Real.log (a n) + Real.log (ratio n) := by
    have ha0 : 0 < a n := a_pos hn
    have ha1 : 0 < a (n + 1) := a_pos (by omega)
    unfold ratio
    rw [Real.log_div (ne_of_gt ha1) (ne_of_gt ha0)]
    ring
  push_cast
  rw [hlog]
  ring

private lemma Slog_mono {n : ℕ} (hn : 3 ≤ n) : Slog 3 ≤ Slog n := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    have hstep := Slog_step (n := k) (by omega)
    have hlt : Real.log (ratio k) < Real.log (ratio (k + 1)) :=
      Real.log_lt_log (ratio_pos (by omega)) (ratio_strict_inc k (by omega))
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpos : 0 < Slog (k + 1) - Slog k := by
      rw [hstep]
      exact mul_pos hk1 (sub_pos.mpr hlt)
    linarith

private lemma two_mul_Slog_three_gt : 8 < 2 * Slog 3 := by
  have hS3 : Slog 3 = Real.log ((134 : ℝ) ^ 3 / (13 : ℝ) ^ 4) := by
    unfold Slog
    rw [ratio_three, a_three]
    have h134 : (0 : ℝ) < 134 := by norm_num
    have h13 : (0 : ℝ) < 13 := by norm_num
    rw [Real.log_div (ne_of_gt h134) (ne_of_gt h13),
      Real.log_div (by positivity : (134 : ℝ) ^ 3 ≠ 0) (by positivity : (13 : ℝ) ^ 4 ≠ 0),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  rw [hS3]
  have hexp : Real.exp 4 < (134 : ℝ) ^ 3 / (13 : ℝ) ^ 4 := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have hpos : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
    have hpow : (Real.exp 1) ^ 4 < (2.7182818286 : ℝ) ^ 4 := by gcongr
    have hnum : (2.7182818286 : ℝ) ^ 4 < (134 : ℝ) ^ 3 / (13 : ℝ) ^ 4 := by norm_num
    linarith
  have h4 : (4 : ℝ) < Real.log ((134 : ℝ) ^ 3 / (13 : ℝ) ^ 4) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hexp
  linarith

private lemma claim3_upper_uBound {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) * ((n : ℝ) + 1) * (Afun n / uBound n - Bfun n / uBound n ^ 2 - 1) < 8 := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < Dpoly x := Dpoly_pos (by linarith)
  have hL : 0 < Lval := Lval_pos
  have hUN : 0 < 2 * x - 3 := by linarith
  have hUD : 0 < 2 * x + 6 := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpoly :
      0 < 8 * Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2 -
        x * (x + 1) * (ANpoly x * Lval * (2 * x - 3) * (2 * x + 6) -
          BNpoly x * (2 * x + 6) ^ 2 - Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) := by
    have heq :
        8 * Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2 -
          x * (x + 1) * (ANpoly x * Lval * (2 * x - 3) * (2 * x + 6) -
            BNpoly x * (2 * x + 6) ^ 2 - Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) =
        (7847280 + 5567616 * Real.sqrt 2) +
          (27900180 + 19769184 * Real.sqrt 2) * t +
          (29709936 + 21041856 * Real.sqrt 2) * t ^ 2 +
          (13575525 + 9613368 * Real.sqrt 2) * t ^ 3 +
          (3014506 + 2134704 * Real.sqrt 2) * t ^ 4 +
          (320815 + 227208 * Real.sqrt 2) * t ^ 5 +
          (13078 + 9264 * Real.sqrt 2) * t ^ 6 := by
      unfold ANpoly BNpoly Dpoly Lval
      rw [hx]
      linear_combination
        (144 * (8 + (t + 3) * (t + 4)) * (t + 5) * (t + 6) ^ 2 * (2 * t + 7) * (2 * t + 3) ^ 2) * hsq
    rw [heq]
    positivity
  unfold uBound Afun Bfun
  change x * (x + 1) *
      (ANpoly x / Dpoly x / (Lval * (2 * x - 3) / (2 * x + 6)) -
        BNpoly x / Dpoly x / (Lval * (2 * x - 3) / (2 * x + 6)) ^ 2 - 1) < 8
  rw [← sub_pos]
  have hdenom : 0 < Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2 := by positivity
  have hrew :
      8 - x * (x + 1) *
        (ANpoly x / Dpoly x / (Lval * (2 * x - 3) / (2 * x + 6)) -
          BNpoly x / Dpoly x / (Lval * (2 * x - 3) / (2 * x + 6)) ^ 2 - 1) =
      (8 * Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2 -
        x * (x + 1) * (ANpoly x * Lval * (2 * x - 3) * (2 * x + 6) -
          BNpoly x * (2 * x + 6) ^ 2 - Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2)) /
        (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) := by
    have h1 : ANpoly x / Dpoly x / (Lval * (2 * x - 3) / (2 * x + 6)) =
        ANpoly x * (2 * x + 6) / (Dpoly x * Lval * (2 * x - 3)) := by
      field_simp [ne_of_gt hD, ne_of_gt hL, ne_of_gt hUN, ne_of_gt hUD]
    have h2 : BNpoly x / Dpoly x / (Lval * (2 * x - 3) / (2 * x + 6)) ^ 2 =
        BNpoly x * (2 * x + 6) ^ 2 / (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) := by
      rw [div_pow, mul_pow]
      field_simp [ne_of_gt hD, ne_of_gt hL, ne_of_gt hUN, ne_of_gt hUD]
    rw [h1, h2, eq_div_iff (ne_of_gt hdenom)]
    have hd : Dpoly x ≠ 0 := ne_of_gt hD
    have hl : Lval ≠ 0 := ne_of_gt hL
    have hu : 2 * x - 3 ≠ 0 := ne_of_gt hUN
    have hmul1 : ANpoly x * (2 * x + 6) / (Dpoly x * Lval * (2 * x - 3)) *
        (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) =
        ANpoly x * Lval * (2 * x - 3) * (2 * x + 6) := by
      have : Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2 =
          (Dpoly x * Lval * (2 * x - 3)) * (Lval * (2 * x - 3)) := by ring
      rw [this, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      ring
    have hmul2 : BNpoly x * (2 * x + 6) ^ 2 / (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) *
        (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) = BNpoly x * (2 * x + 6) ^ 2 :=
      div_mul_cancel₀ _ (by positivity)
    calc (8 - x * (x + 1) * (ANpoly x * (2 * x + 6) / (Dpoly x * Lval * (2 * x - 3)) -
            BNpoly x * (2 * x + 6) ^ 2 / (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) - 1)) *
          (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2)
        = 8 * (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) -
          x * (x + 1) * (ANpoly x * (2 * x + 6) / (Dpoly x * Lval * (2 * x - 3)) *
              (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) -
            BNpoly x * (2 * x + 6) ^ 2 / (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) *
              (Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) -
            Dpoly x * Lval ^ 2 * (2 * x - 3) ^ 2) := by ring
      _ = _ := by rw [hmul1, hmul2]; ring
  rw [hrew]
  exact div_pos hpoly hdenom

private lemma Afun_gt_two_Bfun {n : ℕ} (hn : 3 ≤ n) : 2 * Bfun n < Afun n := by
  set x : ℝ := (n : ℝ)
  set t : ℝ := x - 3
  have ht : 0 ≤ t := by
    have : (3 : ℝ) ≤ x := by dsimp only [x]; exact_mod_cast hn
    linarith
  have hx : x = t + 3 := by linarith
  have hD : 0 < Dpoly x := Dpoly_pos (by linarith)
  unfold Afun Bfun
  change 2 * (BNpoly x / Dpoly x) < ANpoly x / Dpoly x
  rw [← sub_pos, show ANpoly x / Dpoly x - 2 * (BNpoly x / Dpoly x) =
      (ANpoly x - 2 * BNpoly x) / Dpoly x by ring]
  apply div_pos _ hD
  unfold ANpoly BNpoly
  rw [hx]
  have heq :
      4 * (17 * (t + 3) ^ 4 + 68 * (t + 3) ^ 3 + 92 * (t + 3) ^ 2 + 48 * (t + 3) + 9) -
        2 * ((t + 3) * (t + 3 - 1) ^ 2 * (2 * (t + 3) + 3)) =
      16560 + 16752 * t + 6298 * t ^ 2 + 1042 * t ^ 3 + 64 * t ^ 4 := by ring
  rw [heq]
  positivity

private lemma rootRatio_three_lt_two : rootRatio 3 < rootRatio 2 := by
  unfold rootRatio
  rw [a_two, a_three, a_four]
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h13 : (0 : ℝ) < 13 := by norm_num
  have h134 : (0 : ℝ) < 134 := by norm_num
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos h13 _) (Real.rpow_pos_of_pos h2 _)]
  have hpow12 :
      ((134 : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) + 1)) * (2 : ℝ) ^ ((1 : ℝ) / (2 : ℕ))) ^ (12 : ℕ) <
      ((13 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) + 1)) * (13 : ℝ) ^ ((1 : ℝ) / (3 : ℕ))) ^ (12 : ℕ) := by
    have hL :
        ((134 : ℝ) ^ ((1 : ℝ) / ((3 : ℕ) + 1)) * (2 : ℝ) ^ ((1 : ℝ) / (2 : ℕ))) ^ (12 : ℕ) =
        (134 : ℝ) ^ 3 * (2 : ℝ) ^ 6 := by
      rw [mul_pow, ← Real.rpow_natCast ((134 : ℝ) ^ _), ← Real.rpow_natCast ((2 : ℝ) ^ _),
        ← Real.rpow_mul (le_of_lt h134), ← Real.rpow_mul (le_of_lt h2)]
      norm_num
    have hR :
        ((13 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) + 1)) * (13 : ℝ) ^ ((1 : ℝ) / (3 : ℕ))) ^ (12 : ℕ) =
        (13 : ℝ) ^ 8 := by
      rw [mul_pow, ← Real.rpow_natCast ((13 : ℝ) ^ _), ← Real.rpow_natCast ((13 : ℝ) ^ _),
        ← Real.rpow_mul (le_of_lt h13), ← Real.rpow_mul (le_of_lt h13)]
      norm_num
    rw [hL, hR]
    norm_num
  by_contra hge
  push Not at hge
  have h1 : (0 : ℝ) ≤ (13 : ℝ) ^ ((1 : ℝ) / ((2 : ℕ) + 1)) * (13 : ℝ) ^ ((1 : ℝ) / (3 : ℕ)) := by
    positivity
  have := pow_le_pow_left₀ h1 hge 12
  linarith

private lemma rootRatio_strict_dec (n : ℕ) (hn : 1 < n) : rootRatio (n + 1) < rootRatio n := by
  match n with
  | 0 => omega
  | 1 => omega
  | 2 => exact rootRatio_three_lt_two
  | n + 3 =>
    have hm : 3 ≤ n + 3 := by omega
    rw [← Real.log_lt_log_iff (rootRatio_pos (by omega)) (rootRatio_pos (by omega)), ← sub_pos]
    rw [log_rootRatio_eq (by omega), log_rootRatio_eq (by omega)]
    set m : ℕ := n + 3
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
    have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith
    have hident :
        Slog m / ((m : ℝ) * ((m : ℝ) + 1)) - Slog (m + 1) / (((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)) =
        (2 * Slog m - (m : ℝ) * ((m : ℝ) + 1) * (Real.log (ratio (m + 1)) - Real.log (ratio m))) /
          ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) := by
      have hstep := Slog_step (n := m) (by omega)
      have hS1 : Slog (m + 1) = Slog m + ((m : ℝ) + 1) * (Real.log (ratio (m + 1)) - Real.log (ratio m)) := by
        linarith
      rw [hS1]
      push_cast
      field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos, ne_of_gt hm2_pos]
      ring
    rw [hident]
    apply div_pos _ (by positivity)
    have h2S : 8 < 2 * Slog m := by
      have h1 := two_mul_Slog_three_gt
      have h2 := Slog_mono hm
      linarith
    have hlog_le :
        Real.log (ratio (m + 1)) - Real.log (ratio m) ≤ ratio (m + 1) / ratio m - 1 := by
      have hr0 : 0 < ratio m := ratio_pos (by omega)
      have hr1 : 0 < ratio (m + 1) := ratio_pos (by omega)
      rw [← Real.log_div (ne_of_gt hr1) (ne_of_gt hr0)]
      exact Real.log_le_sub_one_of_pos (div_pos hr1 hr0)
    have hstep_le :
        ratio (m + 1) / ratio m ≤ Afun m / uBound m - Bfun m / uBound m ^ 2 := by
      have hrec := ratio_recurrence (n := m) (by omega)
      have hu : uBound m < ratio m := (ratio_sandwich hm).1
      have hu1 : 1 < uBound m := uBound_gt_one hm
      have hu_pos : 0 < uBound m := by linarith
      have hr_pos : 0 < ratio m := by linarith
      have hAB : 2 * Bfun m < Afun m := Afun_gt_two_Bfun hm
      have hB0 : 0 ≤ Bfun m := Bfun_nonneg m
      rw [hrec]
      rw [← sub_nonneg]
      have hrew :
          Afun m / uBound m - Bfun m / uBound m ^ 2 - (Afun m - Bfun m / ratio m) / ratio m =
          (ratio m - uBound m) * (Afun m * ratio m * uBound m - Bfun m * (ratio m + uBound m)) /
            (ratio m ^ 2 * uBound m ^ 2) := by
        field_simp [ne_of_gt hr_pos, ne_of_gt hu_pos]
        ring
      rw [hrew]
      apply div_nonneg _ (by positivity)
      apply mul_nonneg (by linarith)
      have hsum_le : ratio m + uBound m ≤ 2 * (ratio m * uBound m) := by nlinarith
      nlinarith
    have hup : (m : ℝ) * ((m : ℝ) + 1) * (Real.log (ratio (m + 1)) - Real.log (ratio m)) < 8 := by
      calc (m : ℝ) * ((m : ℝ) + 1) * (Real.log (ratio (m + 1)) - Real.log (ratio m))
          ≤ (m : ℝ) * ((m : ℝ) + 1) * (ratio (m + 1) / ratio m - 1) := by
            exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ ≤ (m : ℝ) * ((m : ℝ) + 1) * (Afun m / uBound m - Bfun m / uBound m ^ 2 - 1) := by
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ < 8 := claim3_upper_uBound hm
    linarith

private lemma a_ge_one {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => rw [a_one]
  | succ k hk ih =>
    have hr1 : 1 < ratio k := by
      match k with
      | 1 => rw [ratio_one]; norm_num
      | 2 => rw [ratio_two]; norm_num
      | k + 3 => exact lt_trans (uBound_gt_one (by omega)) (ratio_sandwich (by omega)).1
    unfold ratio at hr1
    have hpos : 0 < a k := by linarith
    have := (one_lt_div hpos).mp hr1
    linarith

private lemma rootRatio_tendsto : Tendsto rootRatio atTop (nhds 1) := by
  have hlog_tendsto : Tendsto (fun n : ℕ => Real.log (rootRatio n)) atTop (nhds 0) := by
    have hhi : Tendsto (fun n : ℕ => Real.log Lval / ((n : ℝ) + 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
        Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · rw [eventually_atTop]
      refine ⟨3, fun n hn => ?_⟩
      rw [log_rootRatio_eq (by omega)]
      have hS : 0 < Slog n := by
        have h1 := two_mul_Slog_three_gt
        have h2 := Slog_mono hn
        linarith
      exact div_nonneg (le_of_lt hS) (by positivity)
    · rw [eventually_atTop]
      refine ⟨3, fun n hn => ?_⟩
      rw [log_rootRatio_eq (by omega)]
      have ha1 : 0 ≤ Real.log (a n) := Real.log_nonneg (a_ge_one (by omega))
      have hvL : vBound n < Lval := by
        unfold vBound
        have hx : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hden : 0 < 2 * (n : ℝ) + 8 := by linarith
        rw [div_lt_iff₀ hden]
        have hL := Lval_pos
        nlinarith
      have hrL : ratio n < Lval := lt_trans (ratio_sandwich hn).2 hvL
      have hlogr : Real.log (ratio n) ≤ Real.log Lval :=
        le_of_lt (Real.log_lt_log (ratio_pos (by omega)) hrL)
      have hS_le : Slog n ≤ (n : ℝ) * Real.log Lval := by
        unfold Slog
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have := mul_le_mul_of_nonneg_left hlogr hn0
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      calc Slog n / ((n : ℝ) * ((n : ℝ) + 1))
          ≤ ((n : ℝ) * Real.log Lval) / ((n : ℝ) * ((n : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hS_le (by positivity)
        _ = Real.log Lval / ((n : ℝ) + 1) := by field_simp [ne_of_gt hn_pos, ne_of_gt hn1_pos]
  have hexp : Tendsto (fun n : ℕ => Real.exp (Real.log (rootRatio n))) atTop (nhds (Real.exp 0)) :=
    (Real.continuous_exp.tendsto 0).comp hlog_tendsto
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  rw [EventuallyEq, eventually_atTop]
  exact ⟨1, fun n hn => Real.exp_log (rootRatio_pos hn)⟩

end OMA.S_oeis_a246875

theorem OMA.solution : type_of% @OMA.S_oeis_a246875.main :=
  ⟨OMA.S_oeis_a246875.ratio_strict_inc,
   OMA.S_oeis_a246875.ratio_tendsto,
   OMA.S_oeis_a246875.rootRatio_strict_dec,
   OMA.S_oeis_a246875.rootRatio_tendsto⟩
