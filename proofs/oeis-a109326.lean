import OMAStatements.S_oeis_a109326

namespace OMA.S_oeis_a109326

private theorem base : 1 < (10 : ℕ) := by decide

private theorem palOf (l : List ℕ) (hv : ∀ d ∈ l, d < 10)
    (hz : ∀ h : l ≠ [], l.getLast h ≠ 0) (hr : l = l.reverse) :
    IsPal (Nat.ofDigits 10 l) := by
  unfold IsPal
  rw [Nat.digits_ofDigits _ base _ hv hz]
  exact hr

private theorem pal_nines (k : ℕ) : IsPal (10 ^ k - 1) := by
  have hv : Nat.ofDigits 10 (List.replicate k 9) = 10 ^ k - 1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, Nat.ofDigits_cons, ih, pow_succ]
      have : 0 < (10 : ℕ) ^ k := by positivity
      omega
  rw [← hv]
  apply palOf
  · simp +contextual
  · intro h
    cases k with
    | zero => simp at h
    | succ k => simp
  · simp

private def mirror (odd : Bool) (q : ℕ) : ℕ :=
  let ds := Nat.digits 10 q
  Nat.ofDigits 10 ((if odd then ds.drop 1 else ds).reverse ++ ds)

private theorem mirror_pal (odd : Bool) {q : ℕ} (hq : q ≠ 0) : IsPal (mirror odd q) := by
  let ds := Nat.digits 10 q
  have hn : ds ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hq
  cases he : ds with
  | nil => contradiction
  | cons d ds' =>
    unfold mirror
    change IsPal (Nat.ofDigits 10 ((if odd then ds.drop 1 else ds).reverse ++ ds))
    apply palOf
    · intro a ha
      apply Nat.digits_lt_base base (b := 10) (m := q)
      rcases List.mem_append.mp ha with ha | ha
      · cases odd
        · exact List.mem_reverse.mp ha
        · exact List.mem_of_mem_drop (List.mem_reverse.mp ha)
      · exact ha
    · intro h
      rw [List.getLast_append_right hn]
      exact Nat.getLast_digit_ne_zero 10 hq
    · cases odd <;> simp [he, List.reverse_cons, List.append_assoc]

private theorem mirror_bounds (odd : Bool) (q h : ℕ)
    (hl : (Nat.digits 10 q).length = h + odd.toNat) :
    10 ^ h * q ≤ mirror odd q ∧ mirror odd q < 10 ^ h * (q+1) := by
  let ds := Nat.digits 10 q
  let low := (if odd then ds.drop 1 else ds).reverse
  have hlen : low.length = h := by
    cases odd <;> simp [low, ds, hl, Bool.toNat]
  have hv : Nat.ofDigits 10 low < 10 ^ h := by
    rw [← hlen]
    apply Nat.ofDigits_lt_base_pow_length base
    intro d hd
    apply Nat.digits_lt_base base (b := 10) (m := q)
    cases odd
    · exact List.mem_reverse.mp hd
    · exact List.mem_of_mem_drop (List.mem_reverse.mp hd)
  change _ ≤ Nat.ofDigits 10 (low ++ ds) ∧ Nat.ofDigits 10 (low ++ ds) < _
  rw [Nat.ofDigits_append, hlen, Nat.ofDigits_digits, Nat.mul_add, Nat.mul_one]
  omega

private theorem digits_len {q k : ℕ} (hk : 0 < k)
    (hl : 10 ^ (k-1) ≤ q) (hu : q < 10 ^ k) :
    (Nat.digits 10 q).length = k := by
  have h₁ := (Nat.lt_digits_length_iff base q).2 hl
  have h₂ := (Nat.digits_length_le_iff base q).2 hu
  omega

-- Reflect either the current prefix or its predecessor to bound the remainder.
private theorem step_bound {x h : ℕ} (odd : Bool) (hk : 0 < h + odd.toNat)
    (hl : 10 ^ h * 10 ^ (h + odd.toNat - 1) ≤ x)
    (hu : x < 10 ^ h * 10 ^ (h + odd.toNat)) :
    step x < 2 * 10 ^ h := by
  let B := (10 : ℕ)^h
  let a := (10 : ℕ)^(h + odd.toNat - 1)
  let q := x / B
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hq : a ≤ q := (Nat.le_div_iff_mul_le hB).2 (by simpa [B, a, mul_comm] using hl)
  have hqu : q < 10 ^ (h + odd.toNat) :=
    (Nat.div_lt_iff_lt_mul hB).2 (by simpa [B, mul_comm] using hu)
  have hx₁ : B*q ≤ x := by simpa [q, mul_comm] using Nat.div_mul_le_self x B
  have hx₂ : x < B*(q+1) := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hB).1 (Nat.lt_succ_self q)
  have usePal {p : ℕ} (hp : IsPal p) (hpx : p ≤ x) (hg : x < p + 2*B) :
      step x < 2*B := by
    have := Nat.le_findGreatest hpx hp
    change p ≤ lp x at this
    unfold step
    omega
  by_cases hp : mirror odd q ≤ x
  · have hm := (mirror_bounds odd q h (digits_len hk hq hqu)).1
    apply usePal (mirror_pal odd (by omega)) hp
    change B*q ≤ mirror odd q at hm
    rw [mul_add, mul_one] at hx₂
    omega
  · by_cases he : q = a
    · apply usePal (pal_nines (h + (h + odd.toNat - 1)))
      · rw [pow_add]
        rw [he] at hx₁
        change B*a-1 ≤ x
        omega
      · rw [pow_add]
        change x < B*a-1+2*B
        rw [he, mul_add, mul_one] at hx₂
        omega
    · have hm := mirror_bounds odd (q-1) h (digits_len hk (q := q-1)
          (by change a ≤ q-1; omega) (by omega))
      have hqq : q - 1 + 1 = q := by omega
      rw [hqq] at hm
      change B*(q-1) ≤ mirror odd (q-1) ∧ mirror odd (q-1) < B*q at hm
      have hle : mirror odd (q-1) ≤ x := le_trans hm.2.le hx₁
      apply usePal (mirror_pal odd (by omega)) hle
      have hm' : B*(q-1) ≤ mirror odd (q-1) := hm.1
      have hsplit : B*q = B*(q-1)+B := by
        conv_lhs => rw [← hqq]
        rw [mul_add, mul_one]
      rw [mul_add, mul_one, hsplit] at hx₂
      omega

private theorem step_short {x h : ℕ} (hx : x < 10 ^ (2*h+1)) :
    step x < 2 * 10 ^ h := by
  by_cases hz : x = 0
  · subst x
    have : 0 < (10 : ℕ)^h := by positivity
    simp [step]
  let k := (Nat.digits 10 x).length
  have hk : 0 < k := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hz)
  have hkl : k ≤ 2*h+1 := (Nat.digits_length_le_iff base x).2 hx
  have hl : 10 ^ (k-1) ≤ x := (Nat.lt_digits_length_iff base x).1 (by change k-1 < k; omega)
  have hu : x < 10 ^ k := (Nat.digits_length_le_iff base x).1 le_rfl
  have hh : k/2 ≤ h := by omega
  have hp : (10 : ℕ)^(k/2) ≤ 10^h := Nat.pow_le_pow_right (by decide) hh
  suffices step x < 2*10^(k/2) by omega
  by_cases he : k % 2 = 0
  · refine step_bound false (by simp [Bool.toNat]; omega) ?_ ?_
    · rw [← pow_add]
      change 10^(k/2 + (k/2 - 1)) ≤ x
      rwa [show k/2 + (k/2 - 1) = k-1 by omega]
    · rw [← pow_add]
      change x < 10^(k/2 + k/2)
      rwa [show k/2 + k/2 = k by omega]
  · refine step_bound true (by simp [Bool.toNat]) ?_ ?_
    · rw [← pow_add]
      change 10^(k/2 + (k/2 + 1 - 1)) ≤ x
      rwa [show k/2 + (k/2 + 1 - 1) = k-1 by omega]
    · rw [← pow_add]
      simpa [Bool.toNat, show k/2 + (k/2 + 1) = k by omega] using hu

private theorem even_pal_mirror {p h : ℕ} (hp : IsPal p)
    (hl : (Nat.digits 10 p).length = 2*h) :
    p = mirror false (p / 10^h) := by
  let ds := Nat.digits 10 p
  let lo := ds.take h
  let hi := ds.drop h
  have hd : lo ++ hi = ds := List.take_append_drop ..
  have hlen : lo.length = h := by simp [lo, ds, hl]; omega
  have hir : lo = hi.reverse := by
    have hr : ds = ds.reverse := hp
    change ds.take h = (ds.drop h).reverse
    conv_lhs => rw [hr]
    rw [List.take_reverse, show ds.length - h = h by change (Nat.digits 10 p).length - h = h; omega]
  have hv : p = Nat.ofDigits 10 lo + 10^h * Nat.ofDigits 10 hi := by
    rw [← Nat.ofDigits_digits 10 p, ← show lo ++ hi = Nat.digits 10 p from hd,
      Nat.ofDigits_append, hlen]
  have hlo : Nat.ofDigits 10 lo < 10^h := by
    rw [← hlen]
    exact Nat.ofDigits_lt_base_pow_length base (fun a ha =>
      Nat.digits_lt_base base (List.mem_of_mem_take ha))
  have hq : p / 10^h = Nat.ofDigits 10 hi := by
    rw [hv, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]
  have hhi : Nat.digits 10 (Nat.ofDigits 10 hi) = hi := by
    apply Nat.digits_ofDigits _ base
    · exact fun a ha => Nat.digits_lt_base base (List.mem_of_mem_drop ha)
    · intro hh
      have hds : ds ≠ [] := by rw [← hd]; simp [hh]
      have hl' := Nat.getLast_digit_ne_zero 10 (Nat.digits_ne_nil_iff_ne_zero.mp hds)
      change ds.getLast hds ≠ 0 at hl'
      simpa [← hd, List.getLast_append_right hh] using hl'
  rw [hq, mirror]
  simp only [Bool.false_eq_true, if_false, hhi]
  rw [← hir, hd, Nat.ofDigits_digits]

private theorem mirror_first (k : ℕ) :
    mirror false (10^(k+1)) = 10^(2*k+3)+1 := by
  have hd : Nat.digits 10 (10^(k+1)) = List.replicate (k+1) 0 ++ [1] := by
    rw [← mul_one (10^(k+1)), Nat.digits_base_pow_mul base (by decide)]
    rfl
  unfold mirror
  simp only [Bool.false_eq_true, if_false]
  rw [Nat.ofDigits_append, List.length_reverse, hd, List.reverse_append,
    List.reverse_replicate, List.reverse_singleton, Nat.ofDigits_append_replicate_zero]
  have hv := Nat.ofDigits_digits 10 (10^(k+1))
  rw [hd] at hv
  rw [hv]
  simp only [List.length_append, List.length_replicate, List.length_singleton, ← pow_add]
  rw [show k+1+1+(k+1) = 2*k+3 by omega]
  change 1 + 10^(2*k+3) = _
  exact Nat.add_comm ..

private theorem mirror_second (k : ℕ) :
    mirror false (10^(k+1)+1) = 10^(2*k+3)+1+11*10^(k+1) := by
  have hd : Nat.digits 10 (10^(k+1)+1) = [1] ++ List.replicate k 0 ++ [1] := by
    have hh := Nat.digits_append_zeroes_append_digits (b := 10) (k := k) (m := 1) (n := 1)
      base (by decide)
    change [1] ++ List.replicate k 0 ++ [1] = Nat.digits 10 (1+10^(1+k)*1) at hh
    rw [Nat.mul_one, add_comm 1 k, add_comm 1 _] at hh
    exact hh.symm
  unfold mirror
  rw [Nat.ofDigits_append, List.length_reverse]
  simp only [Bool.false_eq_true, if_false]
  have hr : (Nat.digits 10 (10^(k+1)+1)).reverse = Nat.digits 10 (10^(k+1)+1) := by
    rw [hd]
    simp [List.reverse_append]
  rw [hr, Nat.ofDigits_digits, hd]
  simp only [List.length_append, List.length_replicate, List.length_singleton]
  have he : 1+k+1 = k+2 := by omega
  rw [he, Nat.mul_add, ← pow_add, show k+2+(k+1) = 2*k+3 by omega]
  rw [pow_succ, pow_succ (n := k+1)]
  ring

-- The first two palindromes of length 2*k+4 have adjacent prefixes.
private theorem first_gap (k x : ℕ) (hx : 10^(2*k+3)+1 ≤ x)
    (hu : x < 10^(2*k+3)+1+11*10^(k+1)) :
    step x = x - (10^(2*k+3)+1) := by
  let B := (10 : ℕ)^(k+2)
  let q := (10 : ℕ)^(k+1)
  let p := (10 : ℕ)^(2*k+3)+1
  have hB : B = 10*q := by simp [B, q, pow_succ, mul_comm]
  have hq : 0 < q := by dsimp [q]; positivity
  have hBp : 0 < B := by omega
  have hf : mirror false q = p := mirror_first k
  have hs : mirror false (q+1) = p+11*q := mirror_second k
  have hqB : q+2 ≤ B := by omega
  have hqdef : q = 10^(k+2-1) := rfl
  have hd : (Nat.digits 10 (q+1)).length = k+2 :=
    digits_len (by omega) (by rw [← hqdef]; omega) (by change q+1 < B; omega)
  have hm := mirror_bounds false (q+1) (k+2) hd
  change B*(q+1) ≤ mirror false (q+1) ∧ mirror false (q+1) < B*(q+1+1) at hm
  have htop : mirror false (q+1) < 10^(2*k+4) := by
    calc
      _ < B*(q+1+1) := hm.2
      _ ≤ B*B := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by dsimp [B]; rw [← pow_add]; congr 1; omega
  have hlow : B*q ≤ p := by
    dsimp [B,q,p]
    rw [← pow_add, show k+2+(k+1) = 2*k+3 by omega]
    omega
  have hp : IsPal p := hf ▸ mirror_pal false hq.ne'
  have hle : p ≤ lp x := Nat.le_findGreatest hx hp
  have hlu : lp x ≤ x := Nat.findGreatest_le _
  have hlp : IsPal (lp x) := Nat.findGreatest_spec hx hp
  have hlen : (Nat.digits 10 (lp x)).length = 2*k+4 := by
    apply digits_len (by omega)
    · have he : 2*k+4-1 = 2*k+3 := by omega
      rw [he]
      change 10^(2*k+3)+1 ≤ lp x at hle
      omega
    · rw [hs] at htop
      change x < p+11*q at hu
      omega
  have hev := even_pal_mirror hlp (h := k+2) (hlen.trans (by omega))
  change lp x = mirror false (lp x / B) at hev
  have hdlo : q ≤ lp x / B := (Nat.le_div_iff_mul_le hBp).2 (by rw [mul_comm]; omega)
  have hdhi : lp x / B < q+2 := by
    apply (Nat.div_lt_iff_lt_mul hBp).2
    rw [mul_comm]
    have hh : mirror false (q+1) < B*(q+2) := hm.2
    rw [hs] at hh
    exact lt_of_le_of_lt hlu (lt_trans hu hh)
  have hdq : lp x / B = q := by
    by_contra hn
    have he : lp x / B = q+1 := by omega
    rw [he, hs] at hev
    change x < p+11*q at hu
    omega
  rw [hdq, hf] at hev
  exact congrArg (x - ·) hev

private def threshold : ℕ → ℕ
  | 0 => 21
  | r+1 => 10^(2^(r+1)+1)+1+threshold r

private theorem threshold_bounds (r : ℕ) :
    2*10^(2^r) ≤ threshold r ∧ threshold r < 11*10^(2^r) ∧
      threshold r + 2 ≤ 10^(2*2^r) := by
  induction r with
  | zero => decide
  | succ r ih =>
    let B := (10 : ℕ)^(2*2^r)
    have he : (2 : ℕ)^(r+1) = 2*2^r := by rw [pow_succ, mul_comm]
    have hB : 100 ≤ B := by
      have h : 0 < (2 : ℕ)^r := by positivity
      exact Nat.pow_le_pow_right (by decide : 0 < (10 : ℕ)) (show 2 ≤ 2*2^r by omega)
    have hBsq : 12*B ≤ B*B := Nat.mul_le_mul_right B (by omega)
    have hpow : (10 : ℕ)^(2*(2*2^r)) = B*B := by
      rw [two_mul, pow_add]
    have hprev : threshold r+2 ≤ B := ih.2.2
    rw [threshold, he, pow_succ, hpow]
    change 2*B ≤ B*10+1+threshold r ∧ B*10+1+threshold r < 11*B ∧
      B*10+1+threshold r+2 ≤ B*B
    omega

private theorem threshold_step (r : ℕ) :
    step (threshold (r+1)) = threshold r ∧
      ∀ x < threshold (r+1), step x < threshold r := by
  let k := 2^r-1
  have hpos : 0 < (2 : ℕ)^r := by positivity
  have hk : k+1 = 2^r := by dsimp [k]; omega
  have he : 2^(r+1)+1 = 2*k+3 := by rw [pow_succ]; omega
  have ht : threshold (r+1) = 10^(2*k+3)+1+threshold r := by rw [threshold, he]
  have hb := threshold_bounds r
  rw [← hk] at hb
  have hten : 0 < (10 : ℕ)^(k+1) := by positivity
  constructor
  · rw [ht, first_gap k _ (by omega) (by omega)]
    omega
  · intro x hx
    rw [ht] at hx
    by_cases hsmall : x < 10^(2*k+3)
    · have hh : 2*k+3 = 2*(k+1)+1 := by omega
      rw [hh] at hsmall
      exact lt_of_lt_of_le (step_short hsmall) hb.1
    · by_cases heq : x = 10^(2*k+3)
      · have hp : x-1 ≤ lp x := by
          apply Nat.le_findGreatest (by omega)
          rw [heq]
          exact pal_nines _
        unfold step
        omega
      · rw [first_gap k _ (by omega) (by omega)]
        omega

-- At the threshold the last two iterates distinguish the hitting time.
-- Every smaller input hits zero by the earlier iterate.
private theorem iterate_threshold (r : ℕ) :
    step^[r+3] (threshold r) = 0 ∧ step^[r+2] (threshold r) ≠ 0 ∧
      ∀ x < threshold r, step^[r+2] x = 0 := by
  induction r with
  | zero =>
    refine ⟨by decide, by decide, ?_⟩
    intro x hx
    change x < 21 at hx
    interval_cases x <;> decide
  | succ r ih =>
    have hs := threshold_step r
    refine ⟨?_, ?_, ?_⟩
    · change step^[(r+3).succ] (threshold (r+1)) = 0
      rw [Function.iterate_succ_apply, hs.1]
      exact ih.1
    · change step^[(r+2).succ] (threshold (r+1)) ≠ 0
      rw [Function.iterate_succ_apply, hs.1]
      exact ih.2.1
    · intro x hx
      change step^[(r+2).succ] x = 0
      rw [Function.iterate_succ_apply]
      exact ih.2.2 _ (hs.2 _ hx)

private theorem iterate_zero (j : ℕ) : step^[j] 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, show step 0 = 0 by rfl, ih]

private theorem least_threshold (r : ℕ) :
    IsLeast {m : ℕ | 0 < m ∧ numPal m = r+3} (threshold r) := by
  have hi := iterate_threshold r
  have hn : numPal (threshold r) = r+3 := by
    apply IsLeast.csInf_eq
    refine ⟨hi.1, ?_⟩
    intro j hj
    change step^[j] (threshold r) = 0 at hj
    change r+3 ≤ j
    by_contra! h
    have he : r+2 = (r+2-j)+j := by omega
    apply hi.2.1
    rw [he, Function.iterate_add_apply, hj, iterate_zero]
  have hpos : 0 < threshold r := by
    have hb := (threshold_bounds r).1
    have : 0 < (10 : ℕ)^(2^r) := by positivity
    omega
  refine ⟨⟨hpos, hn⟩, ?_⟩
  intro x hx
  change 0 < x ∧ numPal x = r+3 at hx
  by_contra! h
  have hhit : r+2 ∈ {j : ℕ | step^[j] x = 0} := hi.2.2 x h
  have hle : numPal x ≤ r+2 := csInf_le (OrderBot.bddBelow _) hhit
  omega

private theorem threshold_sum (r : ℕ) :
    threshold r = (∑ k ∈ Finset.range (r+1), 10^(2^k+1)) + (r+3) - 82 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hsum : 100 ≤ ∑ k ∈ Finset.range (r+1), (10 : ℕ)^(2^k+1) := by
      have hm : 0 ∈ Finset.range (r+1) := Finset.mem_range.mpr (by omega)
      exact Finset.single_le_sum (f := fun k : ℕ => (10 : ℕ)^(2^k+1))
        (fun _ _ => Nat.zero_le _) hm
    rw [Finset.sum_range_succ, threshold, ih]
    generalize (10 : ℕ)^(2^(r+1)+1) = t
    omega

end OMA.S_oeis_a109326

theorem OMA.solution : type_of% @OMA.S_oeis_a109326.main := by
  intro n hn
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = r+3 := ⟨n-3, by omega⟩
  have h : r+3-2 = r+1 := by omega
  rw [h, ← OMA.S_oeis_a109326.threshold_sum]
  exact OMA.S_oeis_a109326.least_threshold r
