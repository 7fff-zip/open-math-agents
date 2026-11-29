import OMAStatements.S_oeis_a380787

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA_A380787_Proof

open OMA.S_oeis_a380787

private lemma sqrt_sq_lt {k : ℕ} (hk : ¬ IsSquare k) : Nat.sqrt k ^ 2 < k := by
  have hle : Nat.sqrt k ^ 2 ≤ k := by
    rw [sq]; exact Nat.sqrt_le k
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hk
  exact ⟨Nat.sqrt k, by rw [← sq]; exact heq.symm⟩

private lemma lt_sqrt_succ_sq (k : ℕ) : k < (Nat.sqrt k + 1) ^ 2 := by
  rw [sq]; exact Nat.lt_succ_sqrt k

private lemma sqrt_pos {k : ℕ} (hk : ¬ IsSquare k) : 0 < Nat.sqrt k := by
  by_contra h
  have h0 : Nat.sqrt k = 0 := Nat.eq_zero_of_not_pos h
  have hlt := lt_sqrt_succ_sq k
  rw [h0] at hlt
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · exact hk ⟨0, by norm_num⟩
  · exact hk ⟨1, by norm_num⟩

/-- Reduced state predicate for `(m, d)` in the continued fraction of `√k`. -/
private def Reduced (k : ℕ) (s : ℕ × ℕ) : Prop :=
  0 < s.2 ∧
  s.1 ≤ Nat.sqrt k ∧
  Nat.sqrt k < s.1 + s.2 ∧
  s.2 ≤ Nat.sqrt k + s.1 ∧
  s.2 ∣ k - s.1 ^ 2

private def flip (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (s.2 * ((Nat.sqrt k + s.1) / s.2) - s.1, s.2)

private def rev (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  (s.1, (k - s.1 ^ 2) / s.2)

private def T (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  rev k (flip k s)

private def Tinv (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  flip k (rev k s)

private def sStar (k : ℕ) : ℕ × ℕ :=
  (Nat.sqrt k, 1)

private def lift (k : ℕ) (s : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (s.1, s.2, (Nat.sqrt k + s.1) / s.2)

private lemma reduced_sStar {k : ℕ} (hk : ¬ IsSquare k) : Reduced k (sStar k) := by
  have ha : 0 < Nat.sqrt k := sqrt_pos hk
  dsimp [Reduced, sStar]
  refine ⟨by norm_num, le_rfl, by omega, by omega, one_dvd _⟩

private lemma flip_sStar (k : ℕ) : flip k (sStar k) = sStar k := by
  simp only [flip, sStar, Nat.div_one, one_mul]
  ext
  · dsimp; omega
  · rfl

private lemma reduced_le_mul_div {k : ℕ} {s : ℕ × ℕ} (hs : Reduced k s) :
    s.1 ≤ s.2 * ((Nat.sqrt k + s.1) / s.2) := by
  rcases hs with ⟨hd, hm, _, hdle, _⟩
  set a0 := Nat.sqrt k
  set q := (a0 + s.1) / s.2
  set r := (a0 + s.1) % s.2
  have hdiv : s.2 * q + r = a0 + s.1 := Nat.div_add_mod (a0 + s.1) s.2
  have hr : r < s.2 := Nat.mod_lt _ hd
  have hq : 1 ≤ q := Nat.div_pos hdle hd
  by_cases hmd : s.1 ≤ s.2
  · calc s.1 ≤ s.2 := hmd
      _ = s.2 * 1 := (mul_one s.2).symm
      _ ≤ s.2 * q := Nat.mul_le_mul_left s.2 hq
  · have hrm : r < s.1 := lt_trans hr (Nat.lt_of_not_ge hmd)
    omega

private lemma flip_add_fst {k : ℕ} {s : ℕ × ℕ} (hs : Reduced k s) :
    (flip k s).1 + s.1 = s.2 * ((Nat.sqrt k + s.1) / s.2) := by
  dsimp [flip]
  exact Nat.sub_add_cancel (reduced_le_mul_div hs)

private lemma reduced_flip {k : ℕ} (hk : ¬ IsSquare k) {s : ℕ × ℕ} (hs : Reduced k s) :
    Reduced k (flip k s) := by
  have hadd := flip_add_fst hs
  rcases hs with ⟨hd, hm, hmd, hdle, hdvd⟩
  set a0 := Nat.sqrt k
  set q := (a0 + s.1) / s.2
  set r := (a0 + s.1) % s.2
  set m' := s.2 * q - s.1
  have hdiv : s.2 * q + r = a0 + s.1 := Nat.div_add_mod (a0 + s.1) s.2
  have hr : r < s.2 := Nat.mod_lt _ hd
  have hq : 1 ≤ q := Nat.div_pos hdle hd
  have hm'_add : m' + s.1 = s.2 * q := hadd
  have hm'_le : m' ≤ a0 := by omega
  have ha0_lt : a0 < m' + s.2 := by omega
  have hd_le' : s.2 ≤ a0 + m' := by
    have h1 : s.2 ≤ s.2 * q := by
      calc s.2 = s.2 * 1 := (mul_one s.2).symm
        _ ≤ s.2 * q := Nat.mul_le_mul_left s.2 hq
    omega
  have hdvd' : s.2 ∣ k - m' ^ 2 := by
    have hlt1 : s.1 ^ 2 < k := lt_of_le_of_lt (Nat.pow_le_pow_left hm 2) (sqrt_sq_lt hk)
    have hlt2 : m' ^ 2 < k := lt_of_le_of_lt (Nat.pow_le_pow_left hm'_le 2) (sqrt_sq_lt hk)
    rw [← Int.natCast_dvd_natCast] at hdvd ⊢
    rw [Nat.cast_sub (le_of_lt hlt1), Nat.cast_pow] at hdvd
    rw [Nat.cast_sub (le_of_lt hlt2), Nat.cast_pow]
    have hkey : ((k : ℤ) - (m' : ℤ) ^ 2) =
        ((k : ℤ) - (s.1 : ℤ) ^ 2) + ((s.1 : ℤ) - (m' : ℤ)) * ((s.2 : ℤ) * (q : ℤ)) := by
      have hcast : (m' : ℤ) + (s.1 : ℤ) = (s.2 : ℤ) * (q : ℤ) := by exact_mod_cast hm'_add
      rw [← hcast]; ring
    rw [hkey]
    refine dvd_add hdvd ?_
    exact ⟨((s.1 : ℤ) - (m' : ℤ)) * (q : ℤ), by ring⟩
  exact ⟨hd, hm'_le, ha0_lt, hd_le', hdvd'⟩

private lemma flip_div_eq {k : ℕ} {s : ℕ × ℕ} (hs : Reduced k s) :
    (Nat.sqrt k + (flip k s).1) / (flip k s).2 = (Nat.sqrt k + s.1) / s.2 := by
  have hadd := flip_add_fst hs
  rcases hs with ⟨hd, hm, hmd, _, _⟩
  dsimp [flip] at hadd ⊢
  set a0 := Nat.sqrt k
  set q := (a0 + s.1) / s.2
  have hsum : a0 + (s.2 * q - s.1) = (a0 - s.1) + s.2 * q := by omega
  rw [hsum, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt (by omega : a0 - s.1 < s.2), zero_add]

private lemma flip_flip {k : ℕ} {s : ℕ × ℕ} (hs : Reduced k s) :
    flip k (flip k s) = s := by
  have hq := flip_div_eq hs
  have hadd := flip_add_fst hs
  dsimp [flip] at hq hadd ⊢
  ext
  · dsimp
    rw [hq]
    omega
  · rfl

private lemma rev_mul_snd {k : ℕ} {s : ℕ × ℕ} (hs : Reduced k s) :
    s.2 * (rev k s).2 = k - s.1 ^ 2 := by
  dsimp [rev]
  exact Nat.mul_div_cancel' hs.2.2.2.2

private lemma reduced_rev {k : ℕ} (hk : ¬ IsSquare k) {s : ℕ × ℕ} (hs : Reduced k s) :
    Reduced k (rev k s) := by
  have hmul := rev_mul_snd hs
  rcases hs with ⟨hd, hm, hmd, hdle, _⟩
  set a0 := Nat.sqrt k
  set d' := (k - s.1 ^ 2) / s.2
  have hsq_lt : a0 ^ 2 < k := sqrt_sq_lt hk
  have hlt_succ : k < (a0 + 1) ^ 2 := lt_sqrt_succ_sq k
  have hm_sq_lt : s.1 ^ 2 < k := lt_of_le_of_lt (Nat.pow_le_pow_left hm 2) hsq_lt
  have hmul' : s.2 * d' = k - s.1 ^ 2 := hmul
  have hd' : 0 < d' := by
    by_contra h0
    have : d' = 0 := Nat.eq_zero_of_not_pos h0
    rw [this, mul_zero] at hmul'
    omega
  have ha0_lt : a0 < s.1 + d' := by
    have h1 : s.2 * (a0 - s.1) < s.2 * d' := by
      have h2 : s.2 * (a0 - s.1) ≤ (a0 + s.1) * (a0 - s.1) := Nat.mul_le_mul_right _ hdle
      have h3 : (a0 + s.1) * (a0 - s.1) = a0 ^ 2 - s.1 ^ 2 := by
        zify [hm, Nat.pow_le_pow_left hm 2]; ring
      have h4 : a0 ^ 2 - s.1 ^ 2 < k - s.1 ^ 2 := by
        have : s.1 ^ 2 ≤ a0 ^ 2 := Nat.pow_le_pow_left hm 2
        omega
      omega
    have h5 : a0 - s.1 < d' := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hd'_le : d' ≤ a0 + s.1 := by
    have h1 : s.2 * d' < s.2 * (a0 + 1 + s.1) := by
      have h2 : k - s.1 ^ 2 < (a0 + 1) ^ 2 - s.1 ^ 2 := by omega
      have h3 : (a0 + 1) ^ 2 - s.1 ^ 2 = (a0 + 1 - s.1) * (a0 + 1 + s.1) := by
        have hle1 : s.1 ≤ a0 + 1 := by omega
        have hle2 : s.1 ^ 2 ≤ (a0 + 1) ^ 2 := Nat.pow_le_pow_left hle1 2
        zify [hle1, hle2]; ring
      have h4 : (a0 + 1 - s.1) * (a0 + 1 + s.1) ≤ s.2 * (a0 + 1 + s.1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h5 : d' < a0 + 1 + s.1 := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hdvd' : d' ∣ k - s.1 ^ 2 := ⟨s.2, by rw [mul_comm, hmul']⟩
  exact ⟨hd', hm, ha0_lt, hd'_le, hdvd'⟩

private lemma rev_rev {k : ℕ} (hk : ¬ IsSquare k) {s : ℕ × ℕ} (hs : Reduced k s) :
    rev k (rev k s) = s := by
  have hmul := rev_mul_snd hs
  have hs' := reduced_rev hk hs
  set d' := (rev k s).2
  have hd'_pos : 0 < d' := hs'.1
  have hmul' : s.2 * d' = k - s.1 ^ 2 := hmul
  ext
  · rfl
  · change (k - s.1 ^ 2) / d' = s.2
    rw [← hmul', mul_comm, Nat.mul_div_cancel_left _ hd'_pos]

private lemma reduced_T {k : ℕ} (hk : ¬ IsSquare k) {s : ℕ × ℕ} (hs : Reduced k s) :
    Reduced k (T k s) :=
  reduced_rev hk (reduced_flip hk hs)

private lemma reduced_T_iter {k : ℕ} (hk : ¬ IsSquare k) {s : ℕ × ℕ} (hs : Reduced k s) (n : ℕ) :
    Reduced k ((T k)^[n] s) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact reduced_T hk ih

private lemma Tinv_T {k : ℕ} (hk : ¬ IsSquare k) {s : ℕ × ℕ} (hs : Reduced k s) :
    Tinv k (T k s) = s := by
  dsimp [Tinv, T]
  rw [rev_rev hk (reduced_flip hk hs), flip_flip hs]

private lemma T_inj {k : ℕ} (hk : ¬ IsSquare k) {s₁ s₂ : ℕ × ℕ}
    (h1 : Reduced k s₁) (h2 : Reduced k s₂) (heq : T k s₁ = T k s₂) : s₁ = s₂ := by
  have := congrArg (Tinv k) heq
  rwa [Tinv_T hk h1, Tinv_T hk h2] at this

private lemma T_iter_inj {k : ℕ} (hk : ¬ IsSquare k) {s₁ s₂ : ℕ × ℕ}
    (h1 : Reduced k s₁) (h2 : Reduced k s₂) (n : ℕ)
    (heq : (T k)^[n] s₁ = (T k)^[n] s₂) : s₁ = s₂ := by
  induction n with
  | zero => exact heq
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
    exact ih (T_inj hk (reduced_T_iter hk h1 n) (reduced_T_iter hk h2 n) heq)

private lemma step_lift (k : ℕ) (s : ℕ × ℕ) : step k (lift k s) = lift k (T k s) := rfl

private lemma step_one_eq (k : ℕ) :
    step k (0, 1, Nat.sqrt k) = lift k (T k (sStar k)) := by
  have hfl := flip_sStar k
  dsimp [T]
  rw [hfl]
  simp [step, lift, rev, sStar]

private lemma step_iter_eq (k : ℕ) : ∀ n : ℕ, 1 ≤ n →
    (step k)^[n] (0, 1, Nat.sqrt k) = lift k ((T k)^[n] (sStar k))
  | 0, h => by omega
  | 1, _ => by
    simp only [Function.iterate_one]
    exact step_one_eq k
  | n + 2, _ => by
    rw [Function.iterate_succ_apply', step_iter_eq k (n + 1) (by omega),
      step_lift, ← Function.iterate_succ_apply' (T k)]

private lemma pq_eq_div (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    pq k n = (Nat.sqrt k + ((T k)^[n] (sStar k)).1) / ((T k)^[n] (sStar k)).2 := by
  unfold pq
  rw [step_iter_eq k n hn]
  rfl

private lemma snd_eq_one_iff_eq_sStar {k : ℕ} {s : ℕ × ℕ} (hs : Reduced k s) :
    s.2 = 1 ↔ s = sStar k := by
  constructor
  · intro h1
    rcases hs with ⟨_, hm, hmd, _, _⟩
    ext
    · dsimp [sStar]; omega
    · exact h1
  · intro h; rw [h]; rfl

private lemma div_eq_two_mul_sqrt_iff {k : ℕ} (hk : ¬ IsSquare k) {s : ℕ × ℕ} (hs : Reduced k s) :
    (Nat.sqrt k + s.1) / s.2 = 2 * Nat.sqrt k ↔ s = sStar k := by
  constructor
  · intro h
    have ha0 : 0 < Nat.sqrt k := sqrt_pos hk
    have hd1 : s.2 = 1 := by
      by_contra hne
      have hd2 : 2 ≤ s.2 := by have := hs.1; omega
      have hle : (Nat.sqrt k + s.1) / s.2 ≤ (2 * Nat.sqrt k) / 2 := by
        calc (Nat.sqrt k + s.1) / s.2
            ≤ (2 * Nat.sqrt k) / s.2 := Nat.div_le_div_right (by have := hs.2.1; omega)
          _ ≤ (2 * Nat.sqrt k) / 2 := Nat.div_le_div_left hd2 (by norm_num)
      omega
    exact (snd_eq_one_iff_eq_sStar hs).1 hd1
  · intro h
    rw [h]
    simp only [sStar, Nat.div_one]
    omega

private lemma exists_period {k : ℕ} (hk : ¬ IsSquare k) :
    ∃ L : ℕ, 0 < L ∧ pq k L = 2 * Nat.sqrt k := by
  set a0 := Nat.sqrt k
  set B : Finset (ℕ × ℕ) := Finset.Icc 0 a0 ×ˢ Finset.Icc 0 (2 * a0)
  have hmaps : ∀ n ∈ Finset.range (B.card + 1), (T k)^[n] (sStar k) ∈ B := by
    intro n _
    have hred := reduced_T_iter hk (reduced_sStar hk) n
    simp only [B, Finset.mem_product, Finset.mem_Icc]
    have hm := hred.2.1
    have hd := hred.2.2.2.1
    exact ⟨⟨Nat.zero_le _, hm⟩, ⟨Nat.zero_le _, by omega⟩⟩
  have hlt : B.card < (Finset.range (B.card + 1)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps
  clear hi hj
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (by omega)
  have hsub : j = i + (j - i) := by omega
  rw [hsub, Function.iterate_add_apply] at heq
  have hret : (T k)^[j - i] (sStar k) = sStar k :=
    (T_iter_inj hk (reduced_sStar hk) (reduced_T_iter hk (reduced_sStar hk) (j - i)) i heq).symm
  refine ⟨j - i, by omega, ?_⟩
  rw [pq_eq_div k (by omega)]
  exact (div_eq_two_mul_sqrt_iff hk (reduced_T_iter hk (reduced_sStar hk) (j - i))).2 hret

private lemma period_pos {k : ℕ} (hk : ¬ IsSquare k) : 0 < period k := by
  exact (Nat.sInf_mem (exists_period hk)).1

private lemma pq_period {k : ℕ} (hk : ¬ IsSquare k) : pq k (period k) = 2 * Nat.sqrt k := by
  exact (Nat.sInf_mem (exists_period hk)).2

private lemma T_iter_period {k : ℕ} (hk : ¬ IsSquare k) :
    (T k)^[period k] (sStar k) = sStar k := by
  have hpos := period_pos hk
  have hpq := pq_period hk
  rw [pq_eq_div k hpos] at hpq
  exact (div_eq_two_mul_sqrt_iff hk (reduced_T_iter hk (reduced_sStar hk) (period k))).1 hpq

private lemma T_iter_ne_sStar_of_lt {k : ℕ} (hk : ¬ IsSquare k) {n : ℕ}
    (hn0 : 0 < n) (hnL : n < period k) : (T k)^[n] (sStar k) ≠ sStar k := by
  intro heq
  have hpq : pq k n = 2 * Nat.sqrt k := by
    rw [pq_eq_div k hn0]
    exact (div_eq_two_mul_sqrt_iff hk (reduced_T_iter hk (reduced_sStar hk) n)).2 heq
  have hle : period k ≤ n := Nat.sInf_le ⟨hn0, hpq⟩
  omega

private lemma palindrome {k : ℕ} (hk : ¬ IsSquare k) :
    ∀ i ≤ period k, flip k ((T k)^[i] (sStar k)) = (T k)^[period k - i] (sStar k) := by
  intro i hi
  induction i with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.sub_zero]
    rw [flip_sStar, T_iter_period hk]
  | succ i ih =>
    have hprev := ih (by omega)
    have hsplit : period k - i = (period k - (i + 1)) + 1 := by omega
    rw [hsplit, Function.iterate_succ_apply'] at hprev
    have hred_r : Reduced k ((T k)^[period k - (i + 1)] (sStar k)) :=
      reduced_T_iter hk (reduced_sStar hk) _
    have hred_rf : Reduced k (flip k ((T k)^[period k - (i + 1)] (sStar k))) :=
      reduced_flip hk hred_r
    have h1 : rev k (flip k ((T k)^[i] (sStar k))) =
        rev k (rev k (flip k ((T k)^[period k - (i + 1)] (sStar k)))) :=
      congrArg (rev k) hprev
    rw [rev_rev hk hred_rf] at h1
    have hstep : rev k (flip k ((T k)^[i] (sStar k))) = (T k)^[i + 1] (sStar k) :=
      (Function.iterate_succ_apply' (T k) i (sStar k)).symm
    rw [hstep] at h1
    have h2 := congrArg (flip k) h1
    rwa [flip_flip hred_r] at h2

/-! ### Convergent quadratic-form identity for Part 1 -/

private def stateM (k n : ℕ) : ℕ := ((step k)^[n] (0, 1, Nat.sqrt k)).1
private def stateD (k n : ℕ) : ℕ := ((step k)^[n] (0, 1, Nat.sqrt k)).2.1

private lemma stateM_zero (k : ℕ) : stateM k 0 = 0 := rfl
private lemma stateD_zero (k : ℕ) : stateD k 0 = 1 := rfl
private lemma stateM_one (k : ℕ) : stateM k 1 = Nat.sqrt k := by
  simp [stateM, step]
private lemma stateD_one (k : ℕ) : stateD k 1 = k - Nat.sqrt k ^ 2 := by
  simp [stateD, step]

private lemma stateD_pos {k : ℕ} (hk : ¬ IsSquare k) (n : ℕ) : 0 < stateD k n := by
  cases n with
  | zero => exact Nat.one_pos
  | succ n =>
    unfold stateD
    rw [step_iter_eq k (n + 1) (Nat.succ_pos n)]
    exact (reduced_T_iter hk (reduced_sStar hk) (n + 1)).1

private lemma stateM_add_eq {k : ℕ} (hk : ¬ IsSquare k) (n : ℕ) :
    stateM k (n + 1) + stateM k n = stateD k n * pq k n := by
  cases n with
  | zero =>
    simp [stateM, stateD, pq, step]
  | succ n =>
    have hred := reduced_T_iter hk (reduced_sStar hk) (n + 1)
    have hadd := flip_add_fst hred
    unfold stateM stateD pq
    rw [step_iter_eq k (n + 2) (by omega), step_iter_eq k (n + 1) (by omega)]
    rw [Function.iterate_succ_apply']
    dsimp [lift, T, rev]
    exact hadd

private lemma stateD_mul_eq {k : ℕ} (hk : ¬ IsSquare k) (n : ℕ) :
    stateD k n * stateD k (n + 1) + stateM k (n + 1) ^ 2 = k := by
  cases n with
  | zero =>
    rw [stateD_zero, stateD_one, stateM_one, one_mul]
    exact Nat.sub_add_cancel (le_of_lt (sqrt_sq_lt hk))
  | succ n =>
    set s := (T k)^[n + 1] (sStar k)
    have hred : Reduced k s := reduced_T_iter hk (reduced_sStar hk) (n + 1)
    have hrf := reduced_flip hk hred
    have hmul := rev_mul_snd hrf
    have hm_le : (flip k s).1 ^ 2 ≤ k :=
      le_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_left hrf.2.1 2) (sqrt_sq_lt hk))
    have hD1 : stateD k (n + 1) = s.2 := by
      unfold stateD; rw [step_iter_eq k (n + 1) (by omega)]; rfl
    have hD2 : stateD k (n + 2) = (rev k (flip k s)).2 := by
      unfold stateD; rw [step_iter_eq k (n + 2) (by omega), Function.iterate_succ_apply']; rfl
    have hM2 : stateM k (n + 2) = (flip k s).1 := by
      unfold stateM; rw [step_iter_eq k (n + 2) (by omega), Function.iterate_succ_apply']; rfl
    rw [hD1, hD2, hM2]
    have hs2 : s.2 = (flip k s).2 := rfl
    rw [hs2, hmul]
    exact Nat.sub_add_cancel hm_le

private def conv (k : ℕ) : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (1, 0, Nat.sqrt k, 1)
  | n + 1 =>
    let (p0, q0, p1, q1) := conv k n
    let a : ℤ := pq k (n + 1)
    (p1, q1, a * p1 + p0, a * q1 + q0)

private lemma conv_inv {k : ℕ} (hk : ¬ IsSquare k) (n : ℕ) :
    let (p0, q0, p1, q1) := conv k n
    p0 ^ 2 - (k : ℤ) * q0 ^ 2 = (-1 : ℤ) ^ n * (stateD k n : ℤ) ∧
    p1 ^ 2 - (k : ℤ) * q1 ^ 2 = (-1 : ℤ) ^ (n + 1) * (stateD k (n + 1) : ℤ) ∧
    p1 * p0 - (k : ℤ) * q1 * q0 = (-1 : ℤ) ^ n * (stateM k (n + 1) : ℤ) := by
  induction n with
  | zero =>
    dsimp [conv]
    rw [stateD_zero, stateD_one, stateM_one]
    have hle : Nat.sqrt k ^ 2 ≤ k := le_of_lt (sqrt_sq_lt hk)
    refine ⟨by ring, ?_, by ring⟩
    rw [Nat.cast_sub hle]
    push_cast
    ring
  | succ n ih =>
    rcases hcn : conv k n with ⟨p0, q0, p1, q1⟩
    rw [hcn] at ih
    rcases ih with ⟨h0, h1, h01⟩
    dsimp [conv]
    rw [hcn]
    dsimp only
    set a : ℤ := (pq k (n + 1) : ℤ)
    have hMadd : (stateM k (n + 2) : ℤ) + (stateM k (n + 1) : ℤ) =
        (stateD k (n + 1) : ℤ) * a := by
      dsimp [a]
      exact_mod_cast stateM_add_eq hk (n + 1)
    have hDmul1 : (stateD k n : ℤ) * (stateD k (n + 1) : ℤ) +
        (stateM k (n + 1) : ℤ) ^ 2 = (k : ℤ) := by
      exact_mod_cast stateD_mul_eq hk n
    have hDmul2 : (stateD k (n + 1) : ℤ) * (stateD k (n + 2) : ℤ) +
        (stateM k (n + 2) : ℤ) ^ 2 = (k : ℤ) := by
      exact_mod_cast stateD_mul_eq hk (n + 1)
    have hDn1_ne : (stateD k (n + 1) : ℤ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (stateD_pos hk (n + 1)))
    have hDstep : (stateD k n : ℤ) + 2 * a * (stateM k (n + 1) : ℤ) -
        a ^ 2 * (stateD k (n + 1) : ℤ) = (stateD k (n + 2) : ℤ) := by
      apply mul_left_cancel₀ hDn1_ne
      linear_combination hDmul1 - hDmul2 +
        ((stateM k (n + 2) : ℤ) - (stateM k (n + 1) : ℤ) + a * (stateD k (n + 1) : ℤ)) * hMadd
    refine ⟨h1, ?_, ?_⟩
    · linear_combination a ^ 2 * h1 + 2 * a * h01 + h0 + (-1 : ℤ) ^ n * hDstep
    · linear_combination a * h1 + h01 + (-1 : ℤ) ^ n * hMadd

private lemma exists_pell_stateD {k : ℕ} (hk : ¬ IsSquare k) (n : ℕ) :
    ∃ p q : ℤ, p ^ 2 - (k : ℤ) * q ^ 2 = (-1 : ℤ) ^ n * (stateD k n : ℤ) := by
  have h := conv_inv hk n
  rcases hcn : conv k n with ⟨p0, q0, p1, q1⟩
  rw [hcn] at h
  exact ⟨p0, q0, h.1⟩

private lemma int_sq_mod_four (x : ℤ) : x ^ 2 % 4 = 0 ∨ x ^ 2 % 4 = 1 := by
  have h : x % 2 = 0 ∨ x % 2 = 1 := Int.emod_two_eq_zero_or_one x
  rcases h with h0 | h1
  · left
    have hq : x = 2 * (x / 2) := by omega
    rw [hq]
    have : (2 * (x / 2)) ^ 2 = 4 * (x / 2) ^ 2 := by ring
    rw [this]; omega
  · right
    have hq : x = 2 * (x / 2) + 1 := by omega
    rw [hq]
    have : (2 * (x / 2) + 1) ^ 2 = 4 * ((x / 2) ^ 2 + x / 2) + 1 := by ring
    rw [this]; omega

private lemma mod_four_ne_one_of_pell_two {k n : ℕ} {p q : ℤ}
    (h : p ^ 2 - (k : ℤ) * q ^ 2 = (-1 : ℤ) ^ n * 2) : k % 4 ≠ 1 := by
  intro hk1
  have hp := int_sq_mod_four p
  have hq := int_sq_mod_four q
  have hsign : (-1 : ℤ) ^ n * 2 = 2 ∨ (-1 : ℤ) ^ n * 2 = -2 := by
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [← two_mul, pow_mul]; norm_num
    · right; rw [pow_add, pow_mul]; norm_num
  have hkp : (k : ℤ) = 4 * ((k / 4 : ℕ) : ℤ) + 1 := by
    have : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
    omega
  rw [hkp] at h
  have hmod : (p ^ 2 - (4 * ((k / 4 : ℕ) : ℤ) + 1) * q ^ 2) % 4 =
      (p ^ 2 % 4 - q ^ 2 % 4) % 4 := by
    have : p ^ 2 - (4 * ((k / 4 : ℕ) : ℤ) + 1) * q ^ 2 =
        (p ^ 2 - q ^ 2) + 4 * (-((k / 4 : ℕ) : ℤ) * q ^ 2) := by ring
    rw [this, Int.add_mul_emod_self_left, Int.sub_emod]
  rcases hsign with hs | hs
  · rw [hs] at h
    have : (p ^ 2 % 4 - q ^ 2 % 4) % 4 = 2 := by rw [← hmod, h]; norm_num
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at this <;> norm_num at this
  · rw [hs] at h
    have : (p ^ 2 % 4 - q ^ 2 % 4) % 4 = 2 := by rw [← hmod, h]; norm_num
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [hp, hq] at this <;> norm_num at this

private lemma period_five : period 5 = 1 := by
  have hsq5 : Nat.sqrt 5 = 2 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hnsq : ¬ IsSquare 5 := by
    rintro ⟨r, hr⟩
    have : r ≤ 3 := by nlinarith
    interval_cases r <;> omega
  have hmem : 1 ∈ {L : ℕ | 0 < L ∧ pq 5 L = 2 * Nat.sqrt 5} := by
    refine ⟨by norm_num, ?_⟩
    simp only [pq, Function.iterate_one, step, hsq5]
    norm_num
  have hle : period 5 ≤ 1 := Nat.sInf_le hmem
  have hpos : 0 < period 5 := period_pos hnsq
  omega

private lemma period_thirteen : period 13 = 5 := by
  have hsq13 : Nat.sqrt 13 = 3 :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt.mpr (by norm_num)))
      (Nat.le_sqrt.mpr (by norm_num))
  have hnsq : ¬ IsSquare 13 := by
    rintro ⟨r, hr⟩
    have : r ≤ 4 := by nlinarith
    interval_cases r <;> omega
  have hmem : 5 ∈ {L : ℕ | 0 < L ∧ pq 13 L = 2 * Nat.sqrt 13} := by
    refine ⟨by norm_num, ?_⟩
    simp only [pq, Function.iterate_succ_apply', Function.iterate_zero_apply, step, hsq13]
    norm_num
  have hle : period 13 ≤ 5 := Nat.sInf_le hmem
  have hpos : 0 < period 13 := period_pos hnsq
  have hpq := pq_period hnsq
  have hne1 : pq 13 1 ≠ 2 * Nat.sqrt 13 := by
    simp only [pq, Function.iterate_one, step, hsq13]; norm_num
  have hne2 : pq 13 2 ≠ 2 * Nat.sqrt 13 := by
    simp only [pq, Function.iterate_succ_apply', Function.iterate_zero_apply, step, hsq13]; norm_num
  have hne3 : pq 13 3 ≠ 2 * Nat.sqrt 13 := by
    simp only [pq, Function.iterate_succ_apply', Function.iterate_zero_apply, step, hsq13]; norm_num
  have hne4 : pq 13 4 ≠ 2 * Nat.sqrt 13 := by
    simp only [pq, Function.iterate_succ_apply', Function.iterate_zero_apply, step, hsq13]; norm_num
  interval_cases hL : period 13
  · exact absurd (hL ▸ hpq) hne1
  · exact absurd (hL ▸ hpq) hne2
  · exact absurd (hL ▸ hpq) hne3
  · exact absurd (hL ▸ hpq) hne4
  · rfl

private lemma part1 (k : ℕ) (hk : IsTerm k) : k % 4 = 3 := by
  rcases hk with ⟨hodd, hnsq, heven, hmid⟩
  have hmod2 : k % 2 = 1 := Nat.odd_iff.mp hodd
  by_contra hne3
  have hk1 : k % 4 = 1 := by omega
  by_cases ha0 : Nat.sqrt k ≤ 3
  · have hlt : k < 16 := by
      have := lt_sqrt_succ_sq k
      nlinarith
    have hk513 : k = 5 ∨ k = 13 := by
      have hne1 : k ≠ 1 := by rintro rfl; exact hnsq ⟨1, by norm_num⟩
      have hne9 : k ≠ 9 := by rintro rfl; exact hnsq ⟨3, by norm_num⟩
      omega
    rcases hk513 with rfl | rfl
    · rw [period_five] at heven; exact absurd heven (by decide)
    · rw [period_thirteen] at heven; exact absurd heven (by decide)
  · have ha4 : 4 ≤ Nat.sqrt k := by omega
    set h := period k / 2
    have hLpos := period_pos hnsq
    have h2h : 2 * h = period k := by
      rcases heven with ⟨r, hr⟩
      omega
    have hh_pos : 0 < h := by omega
    have hh_lt : h < period k := by omega
    set s := (T k)^[h] (sStar k)
    have hred : Reduced k s := reduced_T_iter hnsq (reduced_sStar hnsq) h
    have hne_star : s ≠ sStar k := T_iter_ne_sStar_of_lt hnsq hh_pos hh_lt
    have hd_ne1 : s.2 ≠ 1 := fun h1 => hne_star ((snd_eq_one_iff_eq_sStar hred).1 h1)
    have hpq_h : pq k h = (Nat.sqrt k + s.1) / s.2 := pq_eq_div k hh_pos
    have hd_lt3 : s.2 < 3 := by
      by_contra hge3
      have hd3 : 3 ≤ s.2 := by omega
      have hle : pq k h ≤ (2 * Nat.sqrt k) / 3 := by
        rw [hpq_h]
        calc (Nat.sqrt k + s.1) / s.2
            ≤ (2 * Nat.sqrt k) / s.2 := Nat.div_le_div_right (by have := hred.2.1; omega)
          _ ≤ (2 * Nat.sqrt k) / 3 := Nat.div_le_div_left hd3 (by norm_num)
      omega
    have hd2 : s.2 = 2 := by have := hred.1; omega
    have hstateD2 : stateD k h = 2 := by
      unfold stateD
      rw [step_iter_eq k h hh_pos]
      exact hd2
    obtain ⟨p, q, hpell⟩ := exists_pell_stateD hnsq h
    rw [hstateD2] at hpell
    exact mod_four_ne_one_of_pell_two (by exact_mod_cast hpell) hk1

/-! ### Part 2: Every prime `p ≡ 3 (mod 4)` is a term -/

private lemma nat_sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · left
    have : (q + q) ^ 2 = 4 * q ^ 2 := by ring
    rw [this]; omega
  · right
    have : (2 * q + 1) ^ 2 = 4 * (q ^ 2 + q) + 1 := by ring
    rw [this]; omega

private lemma prime_not_isSquare {p : ℕ} (hp : p.Prime) : ¬ IsSquare p := by
  rintro ⟨r, hr⟩
  have hrdvd : r ∣ p := ⟨r, hr⟩
  rcases hp.eq_one_or_self_of_dvd r hrdvd with rfl | rfl
  · norm_num at hr; exact hp.ne_one hr
  · have h2 := hp.two_le
    nlinarith

private lemma period_even_of_mod_four_eq_three {p : ℕ} (hnsq : ¬ IsSquare p) (hp4 : p % 4 = 3) :
    Even (period p) := by
  by_contra hnot
  have hodd : Odd (period p) := Nat.not_even_iff_odd.mp hnot
  rcases hodd with ⟨h, hL⟩
  have hpal := palindrome hnsq h (by omega)
  have hsub : period p - h = h + 1 := by omega
  rw [hsub, Function.iterate_succ_apply'] at hpal
  set s := flip p ((T p)^[h] (sStar p))
  have hred : Reduced p s := reduced_flip hnsq (reduced_T_iter hnsq (reduced_sStar hnsq) h)
  have hrev_eq : s = rev p s := hpal
  have hmul := rev_mul_snd hred
  have hs2 : (rev p s).2 = s.2 := congrArg Prod.snd hrev_eq.symm
  rw [hs2] at hmul
  have hm_sq : s.1 ^ 2 ≤ p := le_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_left hred.2.1 2) (sqrt_sq_lt hnsq))
  have hsum : s.2 ^ 2 + s.1 ^ 2 = p := by
    rw [sq, hmul]
    exact Nat.sub_add_cancel hm_sq
  have h1 := nat_sq_mod_four s.2
  have h2 := nat_sq_mod_four s.1
  omega

private lemma part2 (p : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) : IsTerm p := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  have hnsq : ¬ IsSquare p := prime_not_isSquare hp
  have heven : Even (period p) := period_even_of_mod_four_eq_three hnsq hp4
  refine ⟨hodd, hnsq, heven, ?_⟩
  set h := period p / 2
  have hLpos := period_pos hnsq
  have h2h : 2 * h = period p := by
    rcases heven with ⟨r, hr⟩; omega
  have hh_pos : 0 < h := by omega
  have hh_lt : h < period p := by omega
  set s := (T p)^[h] (sStar p)
  have hred : Reduced p s := reduced_T_iter hnsq (reduced_sStar hnsq) h
  have hpal := palindrome hnsq h (by omega)
  have hsub : period p - h = h := by omega
  rw [hsub] at hpal
  have hadd := flip_add_fst hred
  rw [hpal] at hadd
  set a := (Nat.sqrt p + s.1) / s.2
  change s.1 + s.1 = s.2 * a at hadd
  have h2m : 2 * s.1 = s.2 * a := by omega
  have hne_star : s ≠ sStar p := T_iter_ne_sStar_of_lt hnsq hh_pos hh_lt
  have hd_ne1 : s.2 ≠ 1 := fun h1 => hne_star ((snd_eq_one_iff_eq_sStar hred).1 h1)
  have hd_lt_p : s.2 < p := by
    have hsq := sqrt_sq_lt hnsq
    have ha0 := sqrt_pos hnsq
    have hd_le : s.2 ≤ 2 * Nat.sqrt p := by
      have := hred.2.1; have := hred.2.2.2.1; omega
    have hp3 : 3 ≤ p := by omega
    by_cases h1 : Nat.sqrt p ≤ 2
    · have ha_cases : Nat.sqrt p = 1 ∨ Nat.sqrt p = 2 := by omega
      rcases ha_cases with ha | ha <;> rw [ha] at hsq hd_le <;> omega
    · nlinarith
  have hd_dvd_4p : s.2 ∣ 4 * p := by
    rcases hred.2.2.2.2 with ⟨t, ht⟩
    have hm_sq : s.1 ^ 2 ≤ p :=
      le_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_left hred.2.1 2) (sqrt_sq_lt hnsq))
    have hp_eq : s.2 * t + s.1 ^ 2 = p := by omega
    refine ⟨4 * t + s.2 * a ^ 2, ?_⟩
    calc 4 * p = 4 * (s.2 * t + s.1 ^ 2) := by rw [hp_eq]
      _ = 4 * (s.2 * t) + (2 * s.1) ^ 2 := by ring
      _ = 4 * (s.2 * t) + (s.2 * a) ^ 2 := by rw [h2m]
      _ = s.2 * (4 * t + s.2 * a ^ 2) := by ring
  have hcop : Nat.Coprime s.2 p := by
    rw [Nat.coprime_comm]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hred.1 hd_lt_p)
  have hd_dvd_4 : s.2 ∣ 4 := hcop.dvd_of_dvd_mul_right hd_dvd_4p
  have hd_le4 : s.2 ≤ 4 := Nat.le_of_dvd (by norm_num) hd_dvd_4
  have hd_ne4 : s.2 ≠ 4 := by
    intro h4
    have h2m4 : 2 * s.1 = 4 * a := by rw [h2m, h4]
    have hm_even : 2 ∣ s.1 := ⟨a, by omega⟩
    rcases hm_even with ⟨u, hu⟩
    have h4m : 4 ∣ s.1 ^ 2 := ⟨u ^ 2, by rw [hu]; ring⟩
    have h4sub : 4 ∣ p - s.1 ^ 2 := h4 ▸ hred.2.2.2.2
    have hm_sq : s.1 ^ 2 ≤ p :=
      le_of_lt (lt_of_le_of_lt (Nat.pow_le_pow_left hred.2.1 2) (sqrt_sq_lt hnsq))
    have h4p : 4 ∣ p := by
      have := Nat.dvd_add h4sub h4m
      rwa [Nat.sub_add_cancel hm_sq] at this
    rcases h4p with ⟨v, hv⟩
    omega
  have hd2 : s.2 = 2 := by
    have hd_pos := hred.1
    interval_cases hd : s.2
    · exact absurd rfl hd_ne1
    · rfl
    · exact absurd hd_dvd_4 (by decide)
    · exact absurd rfl hd_ne4
  rw [pq_eq_div p hh_pos]
  change (Nat.sqrt p + s.1) / s.2 = Nat.sqrt p ∨ (Nat.sqrt p + s.1) / s.2 + 1 = Nat.sqrt p
  rw [hd2]
  have hm_le := hred.2.1
  have ha0_lt : Nat.sqrt p < s.1 + 2 := by rw [← hd2]; exact hred.2.2.1
  have hm_cases : s.1 = Nat.sqrt p ∨ s.1 + 1 = Nat.sqrt p := by omega
  rcases hm_cases with h_eq | h_eq
  · left; rw [h_eq]; omega
  · right; omega

end OMA_A380787_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a380787.main :=
  ⟨OMA_A380787_Proof.part1, OMA_A380787_Proof.part2⟩
