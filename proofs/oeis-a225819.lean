import OMAStatements.S_oeis_a225819
import Mathlib

lemma le_a (L : List ℕ) (hp : ∀ y ∈ L, 0 < y) (he : (L.map (· ^ 3)).sum = L.sum ^ 2)
    (y : ℕ) (hy : y ∈ L) : y ≤ OMA.S_oeis_a225819.a L.length := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  unfold OMA.S_oeis_a225819.a
  refine le_trans (Finset.le_sup (f := fun j : Fin L.length => L[j.1]) (Finset.mem_univ ⟨i, hi⟩))
    (le_csSup ?_ ⟨fun j => L[j.1], fun j => hp _ (List.getElem_mem _), ?_, rfl⟩)
  · refine ⟨L.length ^ 2, ?_⟩
    rintro w ⟨v, _, hv, rfl⟩
    refine Finset.sup_le fun j _ => ?_
    have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := v) (fun i _ => Nat.zero_le _) 2
    simp only [Nat.reduceAdd, hv, Finset.card_univ, Fintype.card_fin, Nat.cast_id] at h
    have h1 : v j ≤ ∑ i, v i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (v i)) (Finset.mem_univ j)
    refine le_trans h1 ?_
    rcases Nat.eq_zero_or_pos (∑ i, v i) with h0 | h0
    · omega
    · have h2 : (∑ i, v i) * (∑ i, v i) ^ 2 ≤ L.length ^ 2 * (∑ i, v i) ^ 2 := by
        rw [← pow_succ']
        exact h
      exact le_of_mul_le_mul_right h2 (pow_pos h0 2)
  · have e1 := Fin.sum_univ_fun_getElem L (fun y => y ^ 3)
    have e2 : ∑ j : Fin L.length, L[j.1] = L.sum :=
      (Fin.sum_univ_fun_getElem L (fun y => y)).trans (congrArg List.sum (List.map_id' L))
    exact e1.trans (he.trans (congrArg (· ^ 2) e2.symm))

lemma pairs (x : ℕ) (J : List ℕ) (h : ∀ j ∈ J, j < x) :
    ∃ P : List ℕ, P.length = 2 * J.length ∧ (∀ y ∈ P, 0 < y) ∧ P.sum = 2 * x * J.length ∧
      (P.map (· ^ 3)).sum = 2 * x ^ 3 * J.length + 6 * x * (J.map (· ^ 2)).sum := by
  induction J with
  | nil => exact ⟨[], by simp⟩
  | cons j J ih =>
    obtain ⟨P, h1, h2, h3, h4⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    have hj : j < x := h j (by simp)
    obtain ⟨d, rfl⟩ : ∃ d, x = j + d := ⟨x - j, by omega⟩
    refine ⟨(j + d + j) :: d :: P, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, h1]
      omega
    · simp only [List.mem_cons]
      rintro y (rfl | rfl | hy)
      · omega
      · omega
      · exact h2 y hy
    · simp only [List.sum_cons, List.length_cons, h3]
      ring
    · simp only [List.map_cons, List.sum_cons, List.length_cons, h4]
      ring

lemma big (m : ℕ) (hm : 159999 ≤ m) :
    ∃ y, y ≤ OMA.S_oeis_a225819.a (m + 1) ∧ (m + 1) ^ 5 ≤ 256 * y ^ 4 := by
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.sqrt (Nat.sqrt (m + 1)) := ⟨_, rfl⟩
  have hk20 : 20 ≤ k := by
    rw [hk]
    refine Nat.le_sqrt'.2 (Nat.le_sqrt'.2 ?_)
    norm_num
    omega
  have hk4 : (k ^ 2) ^ 2 ≤ m + 1 := by
    rw [hk]
    exact (Nat.pow_le_pow_left (Nat.sqrt_le' _) 2).trans (Nat.sqrt_le' _)
  have hlt4 : m + 1 < (k + 1) ^ 4 := by
    have a1 : m + 1 < (Nat.sqrt (m + 1) + 1) ^ 2 := Nat.lt_succ_sqrt' _
    have a2 : Nat.sqrt (m + 1) < (k + 1) ^ 2 := by
      rw [hk]
      exact Nat.lt_succ_sqrt' _
    calc m + 1 < _ := a1
      _ ≤ ((k + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left a2 2
      _ = (k + 1) ^ 4 := by ring
  have h1 : 20 * k ^ 3 ≤ m + 1 := by
    have : 20 * k ^ 3 ≤ k * k ^ 3 := Nat.mul_le_mul_right _ hk20
    have e : k * k ^ 3 = (k ^ 2) ^ 2 := by ring
    omega
  have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  obtain ⟨q, hq⟩ : ∃ q, q = (m + k) ^ 2 / (6 * (m + k ^ 3)) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (m + k) ^ 2 % (6 * (m + k ^ 3)) := ⟨_, rfl⟩
  have hdiv : r + 6 * (m + k ^ 3) * q = (m + k) ^ 2 := by
    rw [hr, hq]
    exact Nat.mod_add_div _ _
  have hrlt : r < 6 * (m + k ^ 3) := by
    rw [hr]
    exact Nat.mod_lt _ (by omega)
  have hx : m + 1 ≤ 12 * q := by
    by_contra hc
    have h2 : (m + k) ^ 2 < (m + k ^ 3) * (6 * q + 6) := by nlinarith
    have h3 : (m + k ^ 3) * (12 * q + 12) ≤ (m + k ^ 3) * (m + 12) :=
      Nat.mul_le_mul_left _ (by omega)
    have h4 : (20 * (m + k ^ 3)) * (m + 12) ≤ (21 * m + 1) * (m + 12) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : m ^ 2 ≤ (m + k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h6 : 159999 * m ≤ m * m := Nat.mul_le_mul_right _ hm
    nlinarith
  have hS : q * r ≤ (m + k) ^ 2 := by
    have : q * r ≤ q * (6 * (m + k ^ 3)) := Nat.mul_le_mul_left _ hrlt.le
    nlinarith
  have key : ∀ j, j ^ 2 ≤ q * r / 16 → j < 6 * q := by
    intro j hj
    have h2 : (4 * j) ^ 2 ≤ (m + k) ^ 2 := by
      have e : (4 * j) ^ 2 = 16 * j ^ 2 := by ring
      omega
    have h3 := (Nat.pow_le_pow_iff_left two_ne_zero).1 h2
    omega
  obtain ⟨J, hJl, hJlt, hJ⟩ : ∃ J : List ℕ, J.length ≤ 79 ∧ (∀ j ∈ J, j < 6 * q) ∧
      (J.map (· ^ 2)).sum = q * r := by
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares (q * r / 16)
    refine ⟨List.replicate 16 a ++ List.replicate 16 b ++ List.replicate 16 c ++
      List.replicate 16 d ++ List.replicate (q * r % 16) 1, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · intro j hj
      simp only [List.mem_append, List.mem_replicate] at hj
      rcases hj with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
      iterate 4 exact key _ (by omega)
      omega
    · simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
        smul_eq_mul, one_pow, mul_one]
      omega
  obtain ⟨P, p1, p2, p3, p4⟩ := pairs (6 * q) J hJlt
  obtain ⟨t, ht⟩ : ∃ t, m = 2 * J.length + t := ⟨m - 2 * J.length, by omega⟩
  obtain ⟨L, hL⟩ : ∃ L, L = k * (6 * q) :: (P ++ List.replicate t (6 * q)) := ⟨_, rfl⟩
  have hp : ∀ y ∈ L, 0 < y := by
    rw [hL]
    intro y hy
    simp only [List.mem_cons, List.mem_append, List.mem_replicate] at hy
    rcases hy with rfl | hy | ⟨_, rfl⟩
    · exact Nat.mul_pos (by omega) (by omega)
    · exact p2 y hy
    · omega
  have he : (L.map (· ^ 3)).sum = L.sum ^ 2 := by
    rw [hL]
    simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, smul_eq_mul, p3, p4, hJ]
    have e : k * (6 * q) + (2 * (6 * q) * J.length + t * (6 * q)) = 6 * q * (m + k) := by
      rw [ht]
      ring
    rw [e, mul_pow (6 * q) (m + k), ← hdiv, ht]
    ring
  have hlen : L.length = m + 1 := by
    rw [hL]
    simp only [List.length_cons, List.length_append, List.length_replicate, p1]
    omega
  refine ⟨k * (6 * q), ?_, ?_⟩
  · have := le_a L hp he (k * (6 * q)) (by rw [hL]; simp)
    rwa [hlen] at this
  · have h7 : m + 1 ≤ (2 * k) ^ 4 :=
      le_of_lt (lt_of_lt_of_le hlt4 (Nat.pow_le_pow_left (by omega : k + 1 ≤ 2 * k) 4))
    calc (m + 1) ^ 5 = (m + 1) * (m + 1) ^ 4 := by ring
      _ ≤ (2 * k) ^ 4 * (2 * (6 * q)) ^ 4 :=
          Nat.mul_le_mul h7 (Nat.pow_le_pow_left (by omega) 4)
      _ = 256 * (k * (6 * q)) ^ 4 := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a225819.main := by
  intro ε hε
  filter_upwards [Filter.eventually_ge_atTop 160000,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      (Real.log 256 / (4 * ε))] with n hn hlog
  obtain ⟨y, hy, h⟩ := big (n - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hy h
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with rfl | h0
    · simp at h
      omega
    · exact h0
  have hyR : (0:ℝ) < y := by exact_mod_cast hy0
  have h' : (n:ℝ) ^ 5 ≤ 256 * (y:ℝ) ^ 4 := by exact_mod_cast h
  have hl := Real.log_le_log (pow_pos hn0 5) h'
  rw [Real.log_mul (by norm_num) (pow_pos hyR 4).ne', Real.log_pow, Real.log_pow] at hl
  have hmono : Real.log y ≤ Real.log (OMA.S_oeis_a225819.a n) :=
    Real.log_le_log hyR (by exact_mod_cast hy)
  have hlog' : Real.log 256 / (4 * ε) ≤ Real.log n := hlog
  rw [div_le_iff₀ (by positivity)] at hlog'
  push_cast at hl
  nlinarith
