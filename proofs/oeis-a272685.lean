import OMAStatements.S_oeis_a272685
import Mathlib

-- Problem: OEIS A272685: every term of A272684 occurs in A265432
-- Credit: @Qwer2077

open OMA.S_oeis_a272685

namespace OMA_A272685

private lemma len_eq_of_bounds {m L : ℕ} (hL : 1 ≤ L)
    (h1 : 10 ^ (L - 1) ≤ m) (h2 : m < 10 ^ L) : len m = L := by
  have hm0 : m ≠ 0 := by
    have : 0 < 10 ^ (L - 1) := pow_pos (by norm_num) _
    omega
  simp only [len, if_neg hm0]
  rw [Nat.length_digits 10 m (by norm_num) hm0]
  have hlo : L - 1 ≤ Nat.log 10 m := (Nat.le_log_iff_pow_le (by norm_num) hm0).2 h1
  have hhi : Nat.log 10 m < L := (Nat.log_lt_iff_lt_pow (by norm_num) hm0).2 h2
  omega

private lemma two_le_of_inA272671 {k : ℕ} (hk : InA272671 k) : 2 ≤ k := by
  rcases hk with ⟨hkpos, ⟨s, hs⟩⟩
  by_contra hlt
  have hk1 : k = 1 := by omega
  subst hk1
  have h11 : cat 1 1 = 11 := by decide
  rw [h11] at hs
  have h3 : s ≤ 3 → s * s ≤ 9 := fun h => by nlinarith
  have h4 : 4 ≤ s → 16 ≤ s * s := fun h => by nlinarith
  omega

private lemma exp_zpow_log {x : ℝ} (hx : 0 < x) (p : ℤ) :
    Real.exp ((p : ℝ) * Real.log x) = x ^ p := by
  cases p with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast]
    rw [← Real.log_pow, Real.exp_log (pow_pos hx n)]
  | negSucc n =>
    simp only [Int.cast_negSucc, zpow_negSucc]
    have h1 : -((n + 1 : ℕ) : ℝ) * Real.log x = -Real.log (x ^ (n + 1)) := by
      rw [Real.log_pow]; ring
    rw [h1, Real.exp_neg, Real.exp_log (pow_pos hx (n + 1))]

private lemma dense_log_two_five :
    Dense (AddSubgroup.closure ({Real.log 2, Real.log 5} : Set ℝ) : Set ℝ) := by
  set S : AddSubgroup ℝ := AddSubgroup.closure ({Real.log 2, Real.log 5} : Set ℝ)
  rcases S.dense_or_cyclic with hdense | ⟨a, ha⟩
  · exact hdense
  · exfalso
    have h2mem : Real.log 2 ∈ AddSubgroup.closure ({a} : Set ℝ) := by
      rw [← ha]; exact AddSubgroup.subset_closure (by simp)
    have h5mem : Real.log 5 ∈ AddSubgroup.closure ({a} : Set ℝ) := by
      rw [← ha]; exact AddSubgroup.subset_closure (by simp)
    rcases AddSubgroup.mem_closure_singleton.1 h2mem with ⟨m, hm⟩
    rcases AddSubgroup.mem_closure_singleton.1 h5mem with ⟨n, hn⟩
    rw [zsmul_eq_mul] at hm hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hrel : (n : ℝ) * Real.log 2 = (m : ℝ) * Real.log 5 := by
      calc (n : ℝ) * Real.log 2 = (n : ℝ) * ((m : ℝ) * a) := by rw [hm]
        _ = (m : ℝ) * ((n : ℝ) * a) := by ring
        _ = (m : ℝ) * Real.log 5 := by rw [hn]
    have ha0 : a ≠ 0 := by intro h; subst h; simp at hm; linarith
    have hm0 : m ≠ 0 := by intro h; subst h; simp at hm; linarith
    have hn0 : n ≠ 0 := by intro h; subst h; simp at hn; linarith
    have habs : (n.natAbs : ℝ) * Real.log 2 = (m.natAbs : ℝ) * Real.log 5 := by
      rcases lt_or_gt_of_ne ha0 with haneg | hapos
      · have hmneg : m < 0 := by
          by_contra hge; push Not at hge
          have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
          nlinarith
        have hnneg : n < 0 := by
          by_contra hge; push Not at hge
          have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
          nlinarith
        have hma : (m.natAbs : ℝ) = -(m : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_lt hmneg), Int.cast_neg]
        have hna : (n.natAbs : ℝ) = -(n : ℝ) := by
          rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (le_of_lt hnneg), Int.cast_neg]
        rw [hma, hna]; linarith
      · have hmpos : 0 < m := by
          by_contra hle; push Not at hle
          have : (m : ℝ) ≤ 0 := by exact_mod_cast hle
          nlinarith
        have hnpos : 0 < n := by
          by_contra hle; push Not at hle
          have : (n : ℝ) ≤ 0 := by exact_mod_cast hle
          nlinarith
        have hma : (m.natAbs : ℝ) = (m : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hmpos)]
        have hna : (n.natAbs : ℝ) = (n : ℝ) := by
          rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hnpos)]
        rw [hma, hna]; exact hrel
    have hpow_real : (2 : ℝ) ^ n.natAbs = (5 : ℝ) ^ m.natAbs := by
      have h1 : Real.log ((2 : ℝ) ^ n.natAbs) = Real.log ((5 : ℝ) ^ m.natAbs) := by
        rw [Real.log_pow, Real.log_pow]; exact habs
      have h2 := congr_arg Real.exp h1
      rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at h2
    have hpow_nat : 2 ^ n.natAbs = 5 ^ m.natAbs := by exact_mod_cast hpow_real
    have h2dvd : 2 ∣ 5 ^ m.natAbs := by
      rw [← hpow_nat]
      exact dvd_pow_self 2 (Int.natAbs_ne_zero.2 hn0)
    have hodd : Odd (5 ^ m.natAbs) := Odd.pow (by decide)
    exact Nat.not_even_iff_odd.2 hodd (even_iff_two_dvd.2 h2dvd)

private lemma exists_two_five_in_Ioo {α₁ α₂ : ℝ} (h1 : 0 < α₁) (h12 : α₁ < α₂) :
    ∃ p q : ℤ, α₁ < (2 : ℝ) ^ p * (5 : ℝ) ^ q ∧ (2 : ℝ) ^ p * (5 : ℝ) ^ q < α₂ := by
  have hlog_lt : Real.log α₁ < Real.log α₂ := Real.log_lt_log h1 h12
  have hne : (Set.Ioo (Real.log α₁) (Real.log α₂)).Nonempty :=
    ⟨(Real.log α₁ + Real.log α₂) / 2, by constructor <;> linarith⟩
  obtain ⟨z, hzS, hz1, hz2⟩ := dense_log_two_five.exists_mem_open isOpen_Ioo hne
  have hzS' : z ∈ AddSubgroup.closure ({Real.log 2, Real.log 5} : Set ℝ) := SetLike.mem_coe.1 hzS
  rcases AddSubgroup.mem_closure_pair.1 hzS' with ⟨p, q, hpq⟩
  rw [zsmul_eq_mul, zsmul_eq_mul] at hpq
  have hexp : Real.exp z = (2 : ℝ) ^ p * (5 : ℝ) ^ q := by
    rw [← hpq, Real.exp_add, exp_zpow_log (by norm_num), exp_zpow_log (by norm_num)]
  refine ⟨p, q, ?_, ?_⟩
  · rw [← hexp, ← Real.exp_log h1]
    exact Real.exp_lt_exp.2 hz1
  · rw [← hexp, ← Real.exp_log (lt_trans h1 h12)]
    exact Real.exp_lt_exp.2 hz2

private lemma exists_good_two_five {c : ℕ} (hc1 : 1 ≤ c) :
    ∃ p q : ℤ,
      let α : ℝ := (2 : ℝ) ^ p * (5 : ℝ) ^ q
      (11 / 10 : ℝ) < (c : ℝ) / (4 * α) - α ∧ (c : ℝ) / (4 * α) - α < (7 / 5 : ℝ) := by
  have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  let α₁ : ℝ := (-(7 / 5 : ℝ) + Real.sqrt ((7 / 5 : ℝ) ^ 2 + (c : ℝ))) / 2
  let α₂ : ℝ := (-(11 / 10 : ℝ) + Real.sqrt ((11 / 10 : ℝ) ^ 2 + (c : ℝ))) / 2
  have hα₁_pos : 0 < α₁ := by
    have hlt : (7 / 5 : ℝ) < Real.sqrt ((7 / 5 : ℝ) ^ 2 + (c : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    dsimp only [α₁]; linarith
  have hα_lt : α₁ < α₂ := by
    have hs1 : (11 / 10 : ℝ) < Real.sqrt ((11 / 10 : ℝ) ^ 2 + (c : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hs2 : Real.sqrt ((7 / 5 : ℝ) ^ 2 + (c : ℝ)) <
        Real.sqrt ((11 / 10 : ℝ) ^ 2 + (c : ℝ)) + 3 / 10 := by
      rw [Real.sqrt_lt' (by linarith)]
      have hsq : Real.sqrt ((11 / 10 : ℝ) ^ 2 + (c : ℝ)) ^ 2 = (11 / 10 : ℝ) ^ 2 + (c : ℝ) :=
        Real.sq_sqrt (by positivity)
      nlinarith
    dsimp only [α₁, α₂]; linarith
  obtain ⟨p, q, hα1, hα2⟩ := exists_two_five_in_Ioo hα₁_pos hα_lt
  refine ⟨p, q, ?_, ?_⟩
  · set α : ℝ := (2 : ℝ) ^ p * (5 : ℝ) ^ q
    have hα_pos : 0 < α := by positivity
    have hquad2 : α₂ ^ 2 + (11 / 10 : ℝ) * α₂ = (c : ℝ) / 4 := by
      dsimp only [α₂]
      have hsq : Real.sqrt ((11 / 10 : ℝ) ^ 2 + (c : ℝ)) ^ 2 = (11 / 10 : ℝ) ^ 2 + (c : ℝ) :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have h1 : α ^ 2 + (11 / 10 : ℝ) * α < (c : ℝ) / 4 := by nlinarith
    have h4α : 0 < 4 * α := by linarith
    rw [lt_sub_iff_add_lt, lt_div_iff₀ h4α]
    linarith
  · set α : ℝ := (2 : ℝ) ^ p * (5 : ℝ) ^ q
    have hα_pos : 0 < α := by positivity
    have hquad1 : α₁ ^ 2 + (7 / 5 : ℝ) * α₁ = (c : ℝ) / 4 := by
      dsimp only [α₁]
      have hsq : Real.sqrt ((7 / 5 : ℝ) ^ 2 + (c : ℝ)) ^ 2 = (7 / 5 : ℝ) ^ 2 + (c : ℝ) :=
        Real.sq_sqrt (by positivity)
      nlinarith
    have h1 : (c : ℝ) / 4 < α ^ 2 + (7 / 5 : ℝ) * α := by nlinarith
    have h4α : 0 < 4 * α := by linarith
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h4α]
    linarith

private lemma four_mul_add_sub_sq {A B : ℕ} (h : A ≤ B) :
    4 * A * B + (B - A) ^ 2 = (B + A) ^ 2 := by
  zify [h]; ring

private lemma exists_cat_squares {k : ℕ} (hk : 2 ≤ k) :
    ∃ m : ℕ, IsSquare (cat 1 m) ∧ IsSquare (cat k m) := by
  set c : ℕ := k - 1
  have hc1 : 1 ≤ c := by omega
  obtain ⟨p, q, hf_lo, hf_hi⟩ := exists_good_two_five hc1
  set α : ℝ := (2 : ℝ) ^ p * (5 : ℝ) ^ q
  have hα_pos : 0 < α := by positivity
  set r : ℕ := max p.natAbs q.natAbs + 2
  have hr2 : 2 ≤ r := by omega
  have hrp_nn : 0 ≤ (r : ℤ) + p := by omega
  have hrq_nn : 0 ≤ (r : ℤ) + q := by omega
  have hrp'_nn : 0 ≤ (r : ℤ) - 2 - p := by omega
  have hrq'_nn : 0 ≤ (r : ℤ) - q := by omega
  let u : ℕ := ((r : ℤ) + p).toNat
  let v : ℕ := ((r : ℤ) + q).toNat
  let u' : ℕ := ((r : ℤ) - 2 - p).toNat
  let v' : ℕ := ((r : ℤ) - q).toNat
  have hu_cast : (u : ℤ) = (r : ℤ) + p := Int.toNat_of_nonneg hrp_nn
  have hv_cast : (v : ℤ) = (r : ℤ) + q := Int.toNat_of_nonneg hrq_nn
  have hu'_cast : (u' : ℤ) = (r : ℤ) - 2 - p := Int.toNat_of_nonneg hrp'_nn
  have hv'_cast : (v' : ℤ) = (r : ℤ) - q := Int.toNat_of_nonneg hrq'_nn
  have hu_sum : u + u' + 2 = 2 * r := by omega
  have hv_sum : v + v' = 2 * r := by omega
  let A : ℕ := 2 ^ u * 5 ^ v
  let B : ℕ := c * 2 ^ u' * 5 ^ v'
  have h4AB : 4 * A * B = c * 10 ^ (2 * r) := by
    calc 4 * A * B
        = c * (2 ^ u * 2 ^ u' * 2 ^ 2) * (5 ^ v * 5 ^ v') := by dsimp only [A, B]; ring
      _ = c * 2 ^ (u + u' + 2) * 5 ^ (v + v') := by rw [← pow_add, ← pow_add, ← pow_add]
      _ = c * 2 ^ (2 * r) * 5 ^ (2 * r) := by rw [hu_sum, hv_sum]
      _ = c * (2 * 5) ^ (2 * r) := by rw [mul_pow]; ring
      _ = c * 10 ^ (2 * r) := by norm_num
  have hAR : (A : ℝ) = α * (10 : ℝ) ^ r := by
    have h2u : (2 : ℝ) ^ u = (2 : ℝ) ^ (r : ℤ) * (2 : ℝ) ^ p := by
      rw [← zpow_natCast, hu_cast, zpow_add₀ (by norm_num)]
    have h5v : (5 : ℝ) ^ v = (5 : ℝ) ^ (r : ℤ) * (5 : ℝ) ^ q := by
      rw [← zpow_natCast, hv_cast, zpow_add₀ (by norm_num)]
    calc (A : ℝ) = (2 : ℝ) ^ u * (5 : ℝ) ^ v := by dsimp only [A]; push_cast; rfl
      _ = ((2 : ℝ) ^ p * (5 : ℝ) ^ q) * ((2 : ℝ) ^ r * (5 : ℝ) ^ r) := by
          rw [h2u, h5v, zpow_natCast, zpow_natCast]; ring
      _ = α * (10 : ℝ) ^ r := by dsimp only [α]; rw [← mul_pow]; norm_num
  have hBR : (B : ℝ) = (c : ℝ) / (4 * α) * (10 : ℝ) ^ r := by
    have h4ABR : (4 : ℝ) * (A : ℝ) * (B : ℝ) = (c : ℝ) * (10 : ℝ) ^ (2 * r) := by
      exact_mod_cast h4AB
    have hpow2 : (10 : ℝ) ^ (2 * r) = (10 : ℝ) ^ r * (10 : ℝ) ^ r := by
      rw [two_mul, pow_add]
    have h10pos : (0 : ℝ) < (10 : ℝ) ^ r := by positivity
    have hApos : (0 : ℝ) < (A : ℝ) := by rw [hAR]; positivity
    apply mul_left_cancel₀ (show (4 : ℝ) * (A : ℝ) ≠ 0 by positivity)
    calc (4 : ℝ) * (A : ℝ) * (B : ℝ)
        = (c : ℝ) * ((10 : ℝ) ^ r * (10 : ℝ) ^ r) := by rw [h4ABR, hpow2]
      _ = (4 : ℝ) * (α * (10 : ℝ) ^ r) * ((c : ℝ) / (4 * α) * (10 : ℝ) ^ r) := by
          field_simp [ne_of_gt hα_pos]
      _ = (4 : ℝ) * (A : ℝ) * ((c : ℝ) / (4 * α) * (10 : ℝ) ^ r) := by rw [← hAR]
  have h10r_pos : (0 : ℝ) < (10 : ℝ) ^ r := by positivity
  have hBA_diff : (B : ℝ) - (A : ℝ) = ((c : ℝ) / (4 * α) - α) * (10 : ℝ) ^ r := by
    rw [hBR, hAR]; ring
  have hAB_lt : A < B := by
    have : (A : ℝ) < (B : ℝ) := by
      have : (0 : ℝ) < (B : ℝ) - (A : ℝ) := by rw [hBA_diff]; nlinarith
      linarith
    exact_mod_cast this
  let x : ℕ := B - A
  let y : ℕ := B + A
  have hxR : (x : ℝ) = (B : ℝ) - (A : ℝ) := by
    dsimp only [x]; rw [Nat.cast_sub (le_of_lt hAB_lt)]
  have hx_lo : (11 / 10 : ℝ) * (10 : ℝ) ^ r < (x : ℝ) := by
    rw [hxR, hBA_diff]; exact mul_lt_mul_of_pos_right hf_lo h10r_pos
  have hx_hi : (x : ℝ) < (7 / 5 : ℝ) * (10 : ℝ) ^ r := by
    rw [hxR, hBA_diff]; exact mul_lt_mul_of_pos_right hf_hi h10r_pos
  have hx2_lo_R : (11 / 10 : ℝ) * (10 : ℝ) ^ (2 * r) < (x : ℝ) ^ 2 := by
    have hpow : ((10 : ℝ) ^ r) ^ 2 = (10 : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
    nlinarith
  have hx2_hi_R : (x : ℝ) ^ 2 < 2 * (10 : ℝ) ^ (2 * r) := by
    have hpow : ((10 : ℝ) ^ r) ^ 2 = (10 : ℝ) ^ (2 * r) := by rw [← pow_mul, mul_comm]
    nlinarith
  have hx2_ge : 10 ^ (2 * r) + 10 ^ (2 * r - 1) ≤ x ^ 2 := by
    have h10 : 10 ^ (2 * r) = 10 * 10 ^ (2 * r - 1) := by
      rw [← pow_succ', show 2 * r - 1 + 1 = 2 * r by omega]
    have h10R : (10 : ℝ) ^ (2 * r) = 10 * (10 : ℝ) ^ (2 * r - 1) := by exact_mod_cast h10
    have h1 : ((10 ^ (2 * r) + 10 ^ (2 * r - 1) : ℕ) : ℝ) = (11 / 10 : ℝ) * (10 : ℝ) ^ (2 * r) := by
      push_cast; rw [h10R]; ring
    have h2 : ((10 ^ (2 * r) + 10 ^ (2 * r - 1) : ℕ) : ℝ) ≤ ((x ^ 2 : ℕ) : ℝ) := by
      rw [h1]; push_cast; linarith
    exact_mod_cast h2
  have hx2_lt : x ^ 2 < 2 * 10 ^ (2 * r) := by
    have h2 : ((x ^ 2 : ℕ) : ℝ) < ((2 * 10 ^ (2 * r) : ℕ) : ℝ) := by push_cast; exact hx2_hi_R
    exact_mod_cast h2
  have hle10 : 10 ^ (2 * r) ≤ x ^ 2 := le_trans (Nat.le_add_right _ _) hx2_ge
  let m : ℕ := x ^ 2 - 10 ^ (2 * r)
  have hm_lo : 10 ^ (2 * r - 1) ≤ m := Nat.le_sub_of_add_le' hx2_ge
  have hm_hi : m < 10 ^ (2 * r) := by
    have : x ^ 2 < 10 ^ (2 * r) + 10 ^ (2 * r) := by rw [← two_mul]; exact hx2_lt
    exact Nat.sub_lt_left_of_lt_add hle10 this
  have hlen : len m = 2 * r := len_eq_of_bounds (by omega) hm_lo hm_hi
  refine ⟨m, ⟨x, ?_⟩, ⟨y, ?_⟩⟩
  · simp only [cat, hlen, one_mul, m]
    rw [Nat.add_sub_cancel' hle10, sq]
  · simp only [cat, hlen, m]
    have hk_eq : k = c + 1 := by omega
    rw [hk_eq, add_mul, one_mul, add_assoc, Nat.add_sub_cancel' hle10, ← h4AB,
        four_mul_add_sub_sq (le_of_lt hAB_lt), sq]

end OMA_A272685

theorem OMA.solution : type_of% @OMA.S_oeis_a272685.main := by
  intro k hk
  exact OMA_A272685.exists_cat_squares (OMA_A272685.two_le_of_inA272671 hk.1)
