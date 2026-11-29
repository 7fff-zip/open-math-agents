import OMAStatements.S_oeis_a284790

namespace OMA.P284790
open OMA.S_oeis_a284790

lemma tm_le (j : ℕ) : tm j ≤ 1 := by unfold tm; omega

lemma tm_double (j : ℕ) : tm (2 * j) = tm j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  · unfold tm
    rw [Nat.digits_def' (by norm_num) (by omega)]
    have h1 : 2 * j % 2 = 0 := by omega
    have h2 : 2 * j / 2 = j := by omega
    rw [h1, h2]; simp

lemma tm_odd (j : ℕ) : tm (2 * j + 1) = 1 - tm j := by
  unfold tm
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  rw [h1, h2]; simp; omega

abbrev L (k : ℕ) : Prop := tm k = 1 ∧ tm (k + 1) = 0

def pl : ℕ → ℕ → List ℕ
  | _, 0 => []
  | k, n + 1 => tm k :: (1 - tm k) :: pl (k + 1) n

lemma range'_map (k n : ℕ) : (List.range' (2 * k) (2 * n)).map tm = pl k n := by
  induction n generalizing k with
  | zero => simp [pl]
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, List.range'_succ, List.range'_succ]
    simp only [List.map_cons]
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, ih, tm_double, tm_odd, pl]

def len (k : ℕ) : ℕ := if L k then 2 else 1
def tok (k : ℕ) : List ℕ := if L k then [0] else [tm k, 1 - tm k]

lemma rep_pl (k n : ℕ) (hn : 2 ≤ n) :
    rep (pl k n) = tok k ++ rep (pl (k + len k) (n - len k)) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
  have h1 := tm_le k
  have h2 := tm_le (k + 1)
  rcases (by omega : tm k = 0 ∨ tm k = 1) with ha | ha <;>
  rcases (by omega : tm (k + 1) = 0 ∨ tm (k + 1) = 1) with hb | hb <;>
  simp [len, tok, L, ha, hb, pl, rep]


def S : ℕ → ℕ
  | 0 => 0
  | m + 1 => S m + len (S m)

def F : ℕ → List ℕ
  | 0 => []
  | m + 1 => F m ++ tok (S m)

def ell : ℕ → ℕ
  | 0 => 0
  | m + 1 => ell m + (if L (S m) then 1 else 0)

lemma S_eq (m : ℕ) : S m = m + ell m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [S, ell, len, ih]; split_ifs <;> omega

lemma tok_len (k : ℕ) : (tok k).length = 2 - (if L k then 1 else 0) := by
  unfold tok; split_ifs <;> simp

lemma F_len (m : ℕ) : (F m).length + ell m = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [F, ell, List.length_append, tok_len]; split_ifs <;> omega

lemma ell_le (m : ℕ) : ell m ≤ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [ell]; split_ifs <;> omega

lemma rep_F (m n : ℕ) (h : S m + 1 ≤ n) :
    rep (pl 0 n) = F m ++ rep (pl (S m) (n - S m)) := by
  induction m with
  | zero => simp [S, F]
  | succ m ih =>
    have hl : len (S m) ≤ 2 := by unfold len; split_ifs <;> omega
    have hl1 : 1 ≤ len (S m) := by unfold len; split_ifs <;> omega
    have h' : S m + 1 ≤ n := by simp only [S] at h; omega
    rw [ih h', rep_pl _ _ (by simp only [S] at h; omega), F, List.append_assoc,
      show S (m + 1) = S m + len (S m) from rfl, Nat.sub_sub]

lemma w_eq (i : ℕ) : w i = (F (i + 1)).getD i 0 := by
  have hS : S (i + 1) ≤ 2 * (i + 1) := by rw [S_eq]; have := ell_le (i + 1); omega
  have hF : i + 1 ≤ (F (i + 1)).length := by have := F_len (i + 1); have := ell_le (i + 1); omega
  unfold w
  rw [List.range_eq_range', show 4 * i + 8 = 2 * (2 * i + 4) by ring,
    show (0 : ℕ) = 2 * 0 by rfl, range'_map, rep_F (i + 1) _ (by omega), List.getD_append _ _ _ _ (by omega)]

lemma F_prefix (m k : ℕ) : ∃ t, F (m + k) = F m ++ t := by
  induction k with
  | zero => exact ⟨[], by simp⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ tok (S (m + k)), by rw [← add_assoc, F, ht, List.append_assoc]⟩

lemma w_eq' (m i : ℕ) (h : i < (F m).length) : w i = (F m).getD i 0 := by
  rw [w_eq]
  rcases le_total m (i + 1) with hm | hm
  · obtain ⟨t, ht⟩ := F_prefix m (i + 1 - m)
    rw [show m + (i + 1 - m) = i + 1 by omega] at ht
    rw [ht, List.getD_append _ _ _ _ h]
  · obtain ⟨t, ht⟩ := F_prefix (i + 1) (m - (i + 1))
    have hF : i + 1 ≤ (F (i + 1)).length := by have := F_len (i + 1); have := ell_le (i + 1); omega
    rw [show i + 1 + (m - (i + 1)) = m by omega] at ht
    rw [ht, List.getD_append _ _ _ _ (by omega)]


lemma wF (m k : ℕ) (hk : k < (tok (S m)).length) :
    w ((F m).length + k) = (tok (S m)).getD k 0 := by
  rw [w_eq' (m + 1) _ (by simp only [F, List.length_append]; omega), F,
    List.getD_append_right _ _ _ _ (by omega)]
  congr 1; omega

lemma count_F (m : ℕ) : Nat.count (fun i => w i = 0) (F m).length = m := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    rw [F, List.length_append, Nat.count_add, ih]
    have h1 := tm_le (S m)
    by_cases hL : L (S m)
    · have ht : tok (S m) = [0] := by simp [tok, hL]
      have e0 := wF m 0 (by rw [ht]; simp)
      rw [Nat.add_zero] at e0
      rw [ht] at e0 ⊢
      simp [Nat.count_succ, e0]
    · have ht : tok (S m) = [tm (S m), 1 - tm (S m)] := by simp [tok, hL]
      have e0 := wF m 0 (by rw [ht]; simp)
      rw [Nat.add_zero] at e0
      have e1 := wF m 1 (by rw [ht]; simp)
      rw [ht] at e0 e1 ⊢
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
      simp only [List.length_cons, List.length_nil, Nat.count_succ, Nat.count_zero, add_zero, e0, e1]
      rcases (by omega : tm (S m) = 0 ∨ tm (S m) = 1) with h | h <;> simp [h]

def zpos (m : ℕ) : ℕ := (F m).length + (if L (S m) then 0 else tm (S m))

lemma nth_eq (m : ℕ) : Nat.nth (fun i => w i = 0) m = zpos m := by
  have h1 := tm_le (S m)
  have key : w (zpos m) = 0 ∧ Nat.count (fun i => w i = 0) (zpos m) = m := by
    by_cases hL : L (S m)
    · have ht : tok (S m) = [0] := by simp [tok, hL]
      have e0 := wF m 0 (by rw [ht]; simp)
      rw [Nat.add_zero] at e0
      rw [ht] at e0
      rw [zpos, if_pos hL, Nat.add_zero]
      exact ⟨by simpa using e0, count_F m⟩
    · have ht : tok (S m) = [tm (S m), 1 - tm (S m)] := by simp [tok, hL]
      have e0 := wF m 0 (by rw [ht]; simp)
      rw [Nat.add_zero] at e0
      have e1 := wF m 1 (by rw [ht]; simp)
      rw [ht] at e0 e1
      simp only [List.getD_cons_zero, List.getD_cons_succ] at e0 e1
      rw [zpos, if_neg hL]
      rcases (by omega : tm (S m) = 0 ∨ tm (S m) = 1) with h | h
      · rw [h]; simp only [add_zero] at e0 ⊢; exact ⟨by rw [e0, h], count_F m⟩
      · rw [h]
        refine ⟨by rw [e1, h], ?_⟩
        rw [Nat.count_succ, count_F m]
        simp [e0, h]
  have := Nat.nth_count (p := fun i => w i = 0) key.1
  rwa [key.2] at this


def c : ℕ → ℕ
  | 0 => 0
  | K + 1 => c K + (if L K then 1 else 0)

def d : ℕ → ℕ
  | 0 => 0
  | K + 1 => d K + (if tm K = 0 ∧ tm (K + 1) = 0 then 1 else 0)

def o : ℕ → ℕ
  | 0 => 0
  | K + 1 => o K + tm K

lemma c_S (m : ℕ) : c (S m) = ell m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [S, ell, len]
    by_cases hL : L (S m)
    · rw [if_pos hL, if_pos hL]
      show c (S m + 1) + _ = _
      simp only [c, ih, if_pos hL]
      have : ¬ L (S m + 1) := by
        intro h; have := hL.2; have := h.1; omega
      rw [if_neg this]
    · rw [if_neg hL, if_neg hL]
      simp only [c, ih, if_neg hL]

lemma tm_even' (J : ℕ) : tm (2 * J + 2) = tm (J + 1) := by
  rw [show 2 * J + 2 = 2 * (J + 1) by ring, tm_double]

lemma o_double (J : ℕ) : o (2 * J) = J := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring]
    simp only [o, ih, tm_double, tm_odd]
    have := tm_le J; omega

lemma cd_double (J : ℕ) : c (2 * J) = o J + d J ∧ d (2 * J) = c J := by
  induction J with
  | zero => exact ⟨rfl, rfl⟩
  | succ J ih =>
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring]
    simp only [c, d, o, L, ih.1, ih.2, tm_double, tm_odd, tm_even']
    have h1 := tm_le J
    have h2 := tm_le (J + 1)
    rcases (by omega : tm J = 0 ∨ tm J = 1) with ha | ha <;>
    rcases (by omega : tm (J + 1) = 0 ∨ tm (J + 1) = 1) with hb | hb <;>
    simp [ha, hb] <;> omega

lemma c_four (J : ℕ) : c (4 * J) = J + c J := by
  rw [show 4 * J = 2 * (2 * J) by ring, (cd_double _).1, o_double, (cd_double J).2]

lemma c_mono (K r : ℕ) : c K ≤ c (K + r) ∧ c (K + r) ≤ c K + r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc]; simp only [c]; split_ifs <;> omega

lemma c_bound (K : ℕ) : |3 * (c K : ℤ) - K| ≤ 6 * Nat.sqrt K + 6 := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    obtain ⟨J, r, hr, rfl⟩ : ∃ J r, r < 4 ∧ K = 4 * J + r := ⟨K / 4, K % 4, by omega, by omega⟩
    have hm := c_mono (4 * J) r
    rw [c_four] at hm
    rcases Nat.eq_zero_or_pos J with rfl | hJ
    · simp only [mul_zero, zero_add, c_four, c] at hm ⊢
      rw [abs_le]; constructor <;> push_cast <;> omega
    · have ihJ := ih J (by omega)
      have hs : Nat.sqrt J + 1 ≤ Nat.sqrt (4 * J + r) := by
        rw [Nat.le_sqrt]
        have := Nat.sqrt_le' J
        have := Nat.sqrt_le_self J
        nlinarith
      rw [abs_le] at ihJ ⊢
      obtain ⟨h1, h2⟩ := ihJ
      constructor <;> push_cast <;> omega


lemma int_bound (m : ℕ) :
    |2 * (a (m + 1) : ℤ) - 3 * ((m + 1 : ℕ) : ℤ)| ≤ 6 * Nat.sqrt (S m) + 7 := by
  have ha : a (m + 1) = zpos m + 1 := by simp only [a, Nat.add_sub_cancel, nth_eq]
  have hb := c_bound (S m)
  rw [c_S] at hb
  have hS := S_eq m
  have hF := F_len m
  have ht := tm_le (S m)
  have hz : (F m).length ≤ zpos m ∧ zpos m ≤ (F m).length + 1 := by
    unfold zpos; split_ifs <;> omega
  have hz2 : zpos m = (F m).length ∨ zpos m = (F m).length + 1 := by omega
  rw [ha]
  rw [abs_le] at hb ⊢
  obtain ⟨h1, h2⟩ := hb
  have hS' : (S m : ℤ) = m + ell m := by exact_mod_cast hS
  push_cast at h1 h2 ⊢
  rcases hz2 with h | h <;> rw [h] <;> push_cast <;> constructor <;> omega

end OMA.P284790

open OMA.S_oeis_a284790 in
theorem OMA.solution : type_of% @OMA.S_oeis_a284790.main := by
  have lim : Filter.Tendsto (fun n : ℕ => 10 / Real.sqrt ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1)))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) lim
  have hi := OMA.P284790.int_bound m
  have hS : OMA.P284790.S m ≤ 2 * (m + 1) := by
    rw [OMA.P284790.S_eq]; have := OMA.P284790.ell_le m; omega
  set N : ℝ := ((m + 1 : ℕ) : ℝ) with hN
  set X : ℝ := (a (m + 1) : ℝ) with hX
  have hNpos : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  set s := Real.sqrt N with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hNpos
  have hss : s * s = N := Real.mul_self_sqrt (by linarith)
  have hsq : (Nat.sqrt (OMA.P284790.S m) : ℝ) ≤ 2 * s := by
    calc (Nat.sqrt (OMA.P284790.S m) : ℝ) ≤ Real.sqrt (OMA.P284790.S m) := Real.nat_sqrt_le_real_sqrt
      _ ≤ Real.sqrt (4 * N) := by
          apply Real.sqrt_le_sqrt
          rw [hN]; push_cast; exact_mod_cast (by omega : OMA.P284790.S m ≤ 4 * (m + 1))
      _ = 2 * s := by
          rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  have hr : |2 * X - 3 * N| ≤ 12 * s + 7 := by
    have hi' : |2 * X - 3 * N| ≤ 6 * (Nat.sqrt (OMA.P284790.S m) : ℝ) + 7 := by
      rw [hX, hN]; exact_mod_cast hi
    linarith
  have hNp : 0 < N := by linarith
  rw [Real.norm_eq_abs, show X / N - 3 / 2 = (2 * X - 3 * N) / (2 * N) by field_simp,
    abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * N), div_le_div_iff₀ (by linarith) (by linarith)]
  have hm := mul_le_mul_of_nonneg_right hr (by linarith : (0 : ℝ) ≤ s)
  nlinarith [abs_nonneg (2 * X - 3 * N)]

-- The statement statements/oeis-a284790.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
