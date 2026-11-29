import OMAStatements.S_oeis_a130287

open OMA.S_oeis_a130287

namespace OMAa130287Aux

theorem rz (b : ℕ) : readIn b 0 = 0 := by simp [readIn]

theorem rstep (b N : ℕ) (hN : 0 < N) : readIn b N = N % 10 + b * readIn b (N / 10) := by
  unfold readIn
  rw [Nat.digits_def' (by norm_num) hN, Nat.ofDigits_cons] <;> simp

theorem rsmall (b N : ℕ) (hN : N < 10) : readIn b N = N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; exact rz b
  · rw [rstep b N h, Nat.div_eq_of_lt hN, rz, Nat.mod_eq_of_lt hN] <;> simp

theorem rge (b N : ℕ) (hb : 10 ≤ b) : N ≤ readIn b N := by
  have h := Nat.ofDigits_monotone (Nat.digits 10 N) hb
  rw [Nat.ofDigits_digits] at h
  exact h

theorem g1 (b : ℕ) (hb : 10 ≤ b) : ∀ E N : ℕ, 10 ^ E ≤ N → b ^ E ≤ readIn b N := by
  intro E
  induction E with
  | zero =>
    intro N h
    rw [pow_zero] at h
    rw [pow_zero]
    exact le_trans h (rge b N hb)
  | succ E ih =>
    intro N h
    have hpos : 0 < N := lt_of_lt_of_le (by positivity) h
    have h2 : 10 ^ E ≤ N / 10 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      rw [pow_succ] at h
      exact h
    have h3 := ih (N / 10) h2
    rw [rstep b N hpos, pow_succ]
    calc b ^ E * b ≤ readIn b (N / 10) * b := Nat.mul_le_mul_right b h3
      _ = b * readIn b (N / 10) := Nat.mul_comm _ _
      _ ≤ N % 10 + b * readIn b (N / 10) := Nat.le_add_left _ _

theorem f1 (V : ℕ) (hV : 10 ≤ V) :
    ∀ d k : ℕ, k < 10 ^ (d + 1) → readIn V k + 1 ≤ 10 * V ^ d := by
  intro d
  induction d with
  | zero =>
    intro k h
    have hk : k < 10 := by
      rw [zero_add, pow_one] at h
      exact h
    rw [rsmall V k hk, pow_zero]
    omega
  | succ d ih =>
    intro k h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      rw [rz]
      have hp : 0 < V ^ (d + 1) := by positivity
      omega
    · have h2 : k / 10 < 10 ^ (d + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at h
        exact h
      have h3 := ih (k / 10) h2
      have h4 : V * (readIn V (k / 10) + 1) ≤ V * (10 * V ^ d) := Nat.mul_le_mul_left V h3
      have h5 : k % 10 < 10 := Nat.mod_lt k (by norm_num)
      rw [rstep V k hk, pow_succ]
      nlinarith [h4, h5, hV]

theorem r2 (V k : ℕ) (h1 : 10 ≤ k) (h2 : k ≤ 99) :
    readIn V k = k % 10 + V * (k / 10) := by
  rw [rstep V k (by omega), rsmall V (k / 10) (by omega)]

theorem lowtu (t u V W : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 9) (hu : u ≤ 9) (hVW : V ≤ W)
    (hW : 100 ≤ W) :
    readIn V (10 * t + u) ≤ readIn (10 * t + u) W ∧ 100 ≤ readIn (10 * t + u) W := by
  have a1 := r2 V (10 * t + u) (by omega) (by omega)
  have e1 : (10 * t + u) % 10 = u := by omega
  have e2 : (10 * t + u) / 10 = t := by omega
  rw [e1, e2] at a1
  have a2 := rstep (10 * t + u) W (by omega)
  have a3 := rstep (10 * t + u) (W / 10) (by omega)
  have a4 := rge (10 * t + u) (W / 10 / 10) (by omega)
  have a5 := rge (10 * t + u) W (by omega)
  interval_cases t <;> interval_cases u <;> omega

theorem low (k V W : ℕ) (h1 : 10 ≤ k) (h2 : k ≤ 99) (hVW : V ≤ W) (hW : 100 ≤ W) :
    readIn V k ≤ readIn k W ∧ 100 ≤ readIn k W := by
  have e : 10 * (k / 10) + k % 10 = k := by omega
  have h := lowtu (k / 10) (k % 10) V W (by omega) (by omega) (by omega) hVW hW
  rw [e] at h
  exact h

theorem lowu (u V W : ℕ) (hu : u ≤ 9) (hVW : V ≤ W) (hW : 10 ≤ W) :
    readIn V (10 + u) ≤ readIn (10 + u) W ∧ 10 ≤ readIn (10 + u) W := by
  have a1 := r2 V (10 + u) (by omega) (by omega)
  have e1 : (10 + u) % 10 = u := by omega
  have e2 : (10 + u) / 10 = 1 := by omega
  rw [e1, e2, Nat.mul_one] at a1
  have a2 := rstep (10 + u) W (by omega)
  have a4 := rge (10 + u) (W / 10) (by omega)
  have a5 := rge (10 + u) W (by omega)
  interval_cases u <;> omega

theorem low2 (k V W : ℕ) (h1 : 10 ≤ k) (h2 : k ≤ 19) (hVW : V ≤ W) (hW : 10 ≤ W) :
    readIn V k ≤ readIn k W ∧ 10 ≤ readIn k W := by
  have e : 10 + (k - 10) = k := by omega
  have h := lowu (k - 10) V W (by omega) hVW hW
  rw [e] at h
  exact h

def Q (m V W : ℕ) : Prop :=
  (downFrom m).foldl (fun V k => readIn V k) V ≤ (downFrom m).foldl (fun W b => readIn b W) W

theorem dnil (m : ℕ) (h : m ≤ 10) : downFrom m = [] := by
  simp [downFrom, Nat.sub_eq_zero_of_le h]

theorem dsucc (m : ℕ) (h : 10 ≤ m) : downFrom (m + 1) = m :: downFrom m := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 10 := ⟨m - 10, by omega⟩
  have e1 : j + 10 + 1 - 10 = j + 1 := by omega
  have e2 : j + 10 - 10 = j := by omega
  simp only [downFrom, e1, e2, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg₂ _ (by omega) ?_
  apply List.map_congr_left
  intro i _
  show j + 10 + 1 - 1 - (i + 1) = j + 10 - 1 - i
  omega

theorem Qnil (m V W : ℕ) (h : m ≤ 10) : Q m V W ↔ V ≤ W := by
  unfold Q
  rw [dnil m h]
  rfl

theorem Qsucc (m V W : ℕ) (h : 10 ≤ m) :
    Q (m + 1) V W ↔ Q m (readIn V m) (readIn m W) := by
  unfold Q
  rw [dsucc m h]
  rfl

theorem lowA0 : ∀ m : ℕ, m ≤ 20 → ∀ V W : ℕ, V ≤ W → 10 ≤ W → Q m V W := by
  intro m
  induction m with
  | zero =>
    intro _ V W h _
    exact (Qnil 0 V W (by norm_num)).2 h
  | succ m ih =>
    intro hm V W h hW
    by_cases h10 : 10 ≤ m
    · rw [Qsucc m V W h10]
      obtain ⟨c1, c2⟩ := low2 m V W h10 (by omega) h hW
      exact ih (by omega) _ _ c1 c2
    · exact (Qnil (m + 1) V W (by omega)).2 h

theorem lowA : ∀ m : ℕ, m ≤ 100 → ∀ V W : ℕ, V ≤ W → 100 ≤ W → Q m V W := by
  intro m
  induction m with
  | zero =>
    intro _ V W h _
    exact (Qnil 0 V W (by norm_num)).2 h
  | succ m ih =>
    intro hm V W h hW
    by_cases h10 : 10 ≤ m
    · rw [Qsucc m V W h10]
      obtain ⟨c1, c2⟩ := low m V W h10 (by omega) h hW
      exact ih (by omega) _ _ c1 c2
    · exact (Qnil (m + 1) V W (by omega)).2 h

def Inv (V W : ℕ) : Prop := ∃ E : ℕ, 2 ≤ E ∧ 10 ≤ V ∧ 10 ^ E ≤ W ∧ 10 * V ≤ 99 ^ E

theorem zone (k V W : ℕ) (hk : 100 ≤ k) (h : Inv V W) : Inv (readIn V k) (readIn k W) := by
  obtain ⟨E, hE, hV, hW, hVW⟩ := h
  have p1 : 10 ^ Nat.log 10 k ≤ k := Nat.pow_log_le_self 10 (by omega)
  have p2 : k < 10 ^ (Nat.log 10 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  generalize Nat.log 10 k = d at p1 p2
  have hd : 2 ≤ d := by
    by_contra hc
    have c1 : d + 1 ≤ 2 := by omega
    have c2 : 10 ^ (d + 1) ≤ 10 ^ 2 := Nat.pow_le_pow_right (by norm_num) c1
    have c3 : (10 : ℕ) ^ 2 = 100 := by norm_num
    omega
  refine ⟨d * E, ?_, ?_, ?_, ?_⟩
  · have c := Nat.mul_le_mul hd hE
    omega
  · have s := rstep V k (by omega)
    have t0 : 10 ^ 0 ≤ k / 10 := by
      rw [pow_zero]
      omega
    have t := g1 V hV 0 (k / 10) t0
    rw [pow_zero] at t
    have t2 : V * 1 ≤ V * readIn V (k / 10) := Nat.mul_le_mul_left V t
    rw [s]
    calc 10 ≤ V := hV
      _ = V * 1 := (Nat.mul_one V).symm
      _ ≤ V * readIn V (k / 10) := t2
      _ ≤ k % 10 + V * readIn V (k / 10) := Nat.le_add_left _ _
  · calc 10 ^ (d * E) = (10 ^ d) ^ E := by rw [pow_mul]
      _ ≤ k ^ E := Nat.pow_le_pow_left p1 E
      _ ≤ readIn k W := g1 k (by omega) E W hW
  · have q := f1 V hV d k p2
    have r1 : (10 * V) ^ d ≤ (99 ^ E) ^ d := Nat.pow_le_pow_left hVW d
    have r2 : (100 : ℕ) ≤ 10 ^ d := by
      calc (100 : ℕ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    have r3 : (10 * V) ^ d = 10 ^ d * V ^ d := mul_pow 10 V d
    have r4 : (99 ^ E) ^ d = 99 ^ (d * E) := by rw [← pow_mul, Nat.mul_comm]
    have r5 : 100 * V ^ d ≤ 10 ^ d * V ^ d := Nat.mul_le_mul_right _ r2
    rw [r4, r3] at r1
    linarith

theorem exit99 (V W : ℕ) (h : Inv V W) :
    readIn V 99 ≤ readIn 99 W ∧ 100 ≤ readIn 99 W := by
  obtain ⟨E, hE, hV, hW, hVW⟩ := h
  have a1 := r2 V 99 (by norm_num) (by norm_num)
  have e1 : 99 % 10 = 9 := by norm_num
  have e2 : 99 / 10 = 9 := by norm_num
  rw [e1, e2] at a1
  have a2 := g1 99 (by norm_num) E W hW
  have a3 := rge 99 W (by norm_num)
  have a4 : (100 : ℕ) ≤ 10 ^ E := by
    calc (100 : ℕ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  constructor
  · linarith
  · linarith

theorem big : ∀ m : ℕ, 100 ≤ m → ∀ V W : ℕ, Inv V W → Q m V W := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro V W h
    have c := exit99 V W h
    exact (Qsucc 99 V W (by norm_num)).2 (lowA 99 (by norm_num) _ _ c.1 c.2)
  | succ m hm ih =>
    intro V W h
    exact (Qsucc m V W (by omega)).2 (ih _ _ (zone m V W hm h))

def rd (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, N => if N = 0 then 0 else N % 10 + b * rd b f (N / 10)

theorem rd_eq (b : ℕ) : ∀ f N : ℕ, N < 10 ^ f → rd b f N = readIn b N := by
  intro f
  induction f with
  | zero =>
    intro N h
    rw [pow_zero] at h
    have h0 : N = 0 := by omega
    subst h0
    rw [rz]
    rfl
  | succ f ih =>
    intro N h
    by_cases h0 : N = 0
    · subst h0
      rw [rz]
      rfl
    · have h2 : N / 10 < 10 ^ f := by
        rw [Nat.div_lt_iff_lt_mul (by norm_num)]
        rw [pow_succ] at h
        exact h
      rw [rstep b N (Nat.pos_of_ne_zero h0)]
      show (if N = 0 then 0 else N % 10 + b * rd b f (N / 10)) = _
      rw [if_neg h0, ih (N / 10) h2]

def chk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | f + 1, m, V, W =>
    (decide (V ≤ W) && ((decide (100 ≤ W) && decide (m ≤ 100)) ||
        (decide (10 ≤ W) && decide (m ≤ 20)))) ||
    (decide (100 ≤ m) && decide (10 ≤ V) &&
      ((decide (10 ^ 2 ≤ W) && decide (10 * V ≤ 99 ^ 2)) ||
        (decide (10 ^ 6 ≤ W) && decide (10 * V ≤ 99 ^ 6)))) ||
    (decide (11 ≤ m) && decide (m ≤ 1000) && decide (W < 10 ^ 30) &&
      chk f (m - 1) (rd V 3 (m - 1)) (rd (m - 1) 30 W))

theorem chk_sound : ∀ f m V W : ℕ, chk f m V W = true → Q m V W := by
  intro f
  induction f with
  | zero =>
    intro m V W h
    exact absurd h (by simp [chk])
  | succ f ih =>
    intro m V W h
    simp only [chk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (⟨h1, h2 | h2⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact lowA m h2.2 V W h1 h2.1
    · exact lowA0 m h2.2 V W h1 h2.1
    · exact big m h1 V W ⟨2, le_refl 2, h2, h3.1, h3.2⟩
    · exact big m h1 V W ⟨6, by norm_num, h2, h3.1, h3.2⟩
    · have c3 : (10 : ℕ) ^ 3 = 1000 := by norm_num
      have q1 : rd V 3 (m - 1) = readIn V (m - 1) := rd_eq V 3 (m - 1) (by omega)
      have q2 : rd (m - 1) 30 W = readIn (m - 1) W := rd_eq (m - 1) 30 W h3
      rw [q1, q2] at h4
      have key : Q (m - 1 + 1) V W := (Qsucc (m - 1) V W (by omega)).2 (ih _ _ _ h4)
      have e : m - 1 + 1 = m := by omega
      rw [e] at key
      exact key

theorem small : ∀ n : ℕ, n < 1000 → 10 ≤ n → chk 6 n n n = true := by decide +kernel

theorem pw : ∀ e : ℕ, 3 ≤ e → 10 ^ (e + 2) ≤ 99 ^ e := by
  intro e he
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ e he ih =>
    calc 10 ^ (e + 1 + 2) = 10 * 10 ^ (e + 2) := by ring
      _ ≤ 99 * 99 ^ e := Nat.mul_le_mul (by norm_num) ih
      _ = 99 ^ (e + 1) := by ring

theorem inv_big (n : ℕ) (hn : 1000 ≤ n) : Inv n n := by
  have p1 : 10 ^ Nat.log 10 n ≤ n := Nat.pow_log_le_self 10 (by omega)
  have p2 : n < 10 ^ (Nat.log 10 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  generalize Nat.log 10 n = E at p1 p2
  have hE : 3 ≤ E := by
    by_contra hc
    have c1 : E + 1 ≤ 3 := by omega
    have c2 : 10 ^ (E + 1) ≤ 10 ^ 3 := Nat.pow_le_pow_right (by norm_num) c1
    have c3 : (10 : ℕ) ^ 3 = 1000 := by norm_num
    omega
  refine ⟨E, by omega, by omega, p1, ?_⟩
  have k1 := pw E hE
  have k3 : (10 : ℕ) ^ (E + 2) = 10 * 10 ^ (E + 1) := by ring
  omega

end OMAa130287Aux

open OMAa130287Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a130287.main := by
  intro n hn
  show Q n n n
  by_cases h : n < 1000
  · exact chk_sound 6 n n n (small n h hn)
  · exact big n (by omega) n n (inv_big n (by omega))
