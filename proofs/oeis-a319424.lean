import OMAStatements.S_oeis_a319424

namespace OMA.S_oeis_a319424

/-- Expand alternating binary runs, with base length `k` and the listed extra lengths. -/
private def word (b k : ℕ) : List ℕ → List ℕ
  | [] => []
  | e :: es => List.replicate (k + e) b ++ word (1-b) k es

private def value (s : List ℕ) := Nat.ofDigits 2 s.reverse

private theorem word_length (b k : ℕ) (es : List ℕ) :
    (word b k es).length = k * es.length + es.sum := by
  induction es generalizing b with
  | nil => simp [word]
  | cons e es ih => simp [word, ih, Nat.mul_succ]; omega

private theorem word_binary {b : ℕ} (hb : b < 2) (k : ℕ) (es : List ℕ) :
    ∀ d ∈ word b k es, d < 2 := by
  induction es generalizing b with
  | nil => simp [word]
  | cons e es ih =>
    intro d hd
    simp only [word, List.mem_append] at hd
    rcases hd with hd | hd
    · exact (List.eq_of_mem_replicate hd) ▸ hb
    · exact ih (by omega) d hd

private theorem word_head (b k e : ℕ) (es : List ℕ) (hk : 0 < k) :
    ∃ t, word b k (e :: es) = b :: t := by
  obtain ⟨u, hu⟩ : ∃ u, k + e = u + 1 := ⟨k+e-1, by omega⟩
  exact ⟨List.replicate u b ++ word (1-b) k es, by simp [word, hu, List.replicate_succ]⟩

private theorem encode {b : ℕ} (s : List ℕ) (hb : b < 2)
    (hs : ∀ d ∈ s, d < 2) : ∃ e es, word b 1 (e :: es) = b :: s := by
  induction s generalizing b with
  | nil => exact ⟨0, [], by simp [word]⟩
  | cons c s ih =>
    have hc := hs c (by simp)
    obtain ⟨e, es, h⟩ := ih hc (fun d hd => hs d (by simp [hd]))
    by_cases hbc : b = c
    · subst c
      refine ⟨e+1, es, ?_⟩
      rw [← h]
      simp only [word, ← Nat.add_assoc, List.replicate_succ, List.cons_append]
    · have hc' : 1-b = c := by omega
      exact ⟨0, e::es, by change b :: word (1-b) 1 (e::es) = _; rw [hc', h]⟩

private theorem dup_replicate (b e : ℕ) :
    dup (List.replicate (e+1) b) = List.replicate (e+2) b := by
  induction e with
  | zero => rfl
  | succ e ih =>
    change dup (b :: b :: List.replicate e b) = b :: List.replicate (e+2) b
    rw [dup, if_pos rfl]
    exact congrArg (List.cons b) ih

private theorem dup_run (b e : ℕ) (s : List ℕ)
    (hs : ∀ c t, s = t ++ [c] → c ≠ b) :
    dup (s ++ List.replicate (e+1) b) =
      dup s ++ List.replicate (e+2) b := by
  induction s with
  | nil => simpa only [List.nil_append, dup] using dup_replicate b e
  | cons c s ih =>
    cases s with
    | nil =>
      have h := hs c [] rfl
      change dup (c :: b :: List.replicate e b) = c :: c :: List.replicate (e+2) b
      rw [dup, if_neg h]
      exact congrArg (fun t => c :: c :: t) (dup_replicate b e)
    | cons d s =>
      have hd : ∀ x t, d :: s = t ++ [x] → x ≠ b := by
        intro x t ht
        exact hs x (c::t) (congrArg (List.cons c) ht)
      simp only [List.cons_append, dup]
      rw [← List.cons_append, ih hd]
      split <;> rfl

private theorem dup_word {b : ℕ} (hb : b < 2) (es : List ℕ) :
    dup (word b 1 es).reverse = (word b 2 es).reverse := by
  induction es generalizing b with
  | nil => rfl
  | cons e es ih =>
    simp only [word, List.reverse_append, List.reverse_replicate]
    rw [Nat.add_comm 1 e, Nat.add_comm 2 e, dup_run]
    · rw [ih (by omega)]
    · intro c t ht
      cases es with
      | nil => simp [word] at ht
      | cons f fs =>
        obtain ⟨u, hu⟩ := word_head (1-b) 1 f fs (by omega)
        rw [hu, List.reverse_cons] at ht
        have h := congrArg List.reverse ht
        simp at h
        omega

private theorem value_digits {s : List ℕ} (hs : ∀ d ∈ s, d < 2)
    (h₁ : ∃ t, s = 1 :: t) : Nat.digits 2 (value s) = s.reverse := by
  obtain ⟨t, rfl⟩ := h₁
  apply Nat.digits_ofDigits 2 (by decide)
  · intro d hd
    exact hs d (List.mem_reverse.mp hd)
  · simp

private theorem word_value_digits (k e : ℕ) (es : List ℕ) (hk : 0 < k) :
    Nat.digits 2 (value (word 1 k (e::es))) = (word 1 k (e::es)).reverse :=
  value_digits (word_binary (by decide) _ _) (word_head _ _ _ _ hk)

private theorem value_lt_pow {s : List ℕ} (hs : ∀ d ∈ s, d < 2) :
    value s < 2 ^ s.length := by
  simpa [value] using Nat.ofDigits_lt_base_pow_length (b := 2) (l := s.reverse)
    (by decide) (by simpa using hs)

private theorem value_cons (b : ℕ) (s : List ℕ) :
    value (b :: s) = value s + 2 ^ s.length * b := by
  simp [value, Nat.ofDigits_append, Nat.add_comm, Nat.mul_comm]

private theorem value_pos {s : List ℕ} (h : ∃ t, s = 1 :: t) : 0 < value s := by
  obtain ⟨t, rfl⟩ := h
  rw [value_cons]
  positivity

private theorem value_lt_of_length {s t : List ℕ} (hs : ∀ d ∈ s, d < 2)
    (ht : ∃ u, t = 1 :: u) (hlen : s.length < t.length) : value s < value t := by
  obtain ⟨u, rfl⟩ := ht
  rw [value_cons]
  have h : 2 ^ s.length ≤ 2 ^ u.length :=
    Nat.pow_le_pow_right (by decide) (by simp at hlen; omega)
  have := value_lt_pow hs
  omega

private theorem value_lt_at (p s t : List ℕ)
    (hs : ∀ d ∈ s, d < 2) (hl : s.length = t.length) :
    value (p ++ 0 :: s) < value (p ++ 1 :: t) := by
  induction p with
  | nil =>
    simp only [List.nil_append, value_cons, Nat.mul_zero, Nat.mul_one, Nat.add_zero]
    have := value_lt_pow hs
    rw [hl] at this
    omega
  | cons b p ih =>
    simp only [List.cons_append, value_cons, List.length_append, List.length_cons, hl]
    omega

private def bit (i : ℕ) : ℕ := if i % 2 = 0 then 1 else 0

private theorem bit_succ (i : ℕ) : bit (i+1) = 1 - bit i := by
  unfold bit
  split <;> split <;> omega

private theorem word_zeros (i k p : ℕ) (es : List ℕ) :
    word (bit i) k (List.replicate p 0 ++ es) =
      word (bit i) k (List.replicate p 0) ++ word (bit (i+p)) k es := by
  induction p generalizing i with
  | zero => simp [word]
  | succ p ih =>
    simp only [List.replicate_succ, List.cons_append, word, Nat.add_zero]
    rw [← bit_succ, ih, List.append_assoc]
    rw [show i + 1 + p = i + (p + 1) by omega]

private theorem replicate_append (p q x : ℕ) :
    List.replicate (p+q) x = List.replicate p x ++ List.replicate q x := by
  induction p with
  | zero => simp
  | succ p ih => rw [show p+1+q = p+q+1 by omega, List.replicate_succ, ih,
      List.replicate_succ, List.cons_append]

private theorem first_extra (es : List ℕ) (hs : 0 < es.sum) :
    ∃ p e t, es = List.replicate p 0 ++ e :: t ∧ 0 < e := by
  induction es with
  | nil => simp at hs
  | cons e es ih =>
    by_cases he : e = 0
    · subst e
      obtain ⟨p, a, t, h, ha⟩ := ih (by simpa using hs)
      exact ⟨p+1, a, t, by simp [List.replicate_succ, h], ha⟩
    · exact ⟨0, e, es, rfl, by omega⟩

private theorem zeros_of_sum_zero (es : List ℕ) (hs : es.sum = 0) :
    es = List.replicate es.length 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.sum_cons] at hs
    have he : e = 0 := by omega
    simpa only [he, List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
      using ih (by omega)

-- At the end of the first lengthened run, the alternating comparison word
-- switches digits while the word with extra copies keeps the current digit.
private theorem compare_words (k p e : ℕ) (es fs : List ℕ) (hk : 0 < k) (he : 0 < e)
    (hl : (word 1 k (List.replicate p 0 ++ e::es)).length =
      (word 1 k (List.replicate p 0 ++ 0::0::fs)).length) :
    if bit p = 0 then
      value (word 1 k (List.replicate p 0 ++ e::es)) <
        value (word 1 k (List.replicate p 0 ++ 0::0::fs))
    else
      value (word 1 k (List.replicate p 0 ++ 0::0::fs)) <
        value (word 1 k (List.replicate p 0 ++ e::es)) := by
  let pre := word 1 k (List.replicate p 0) ++ List.replicate k (bit p)
  have h₁ : ∃ s, word 1 k (List.replicate p 0 ++ e::es) = pre ++ bit p :: s := by
    rw [show (1 : ℕ) = bit 0 by rfl, word_zeros]
    simp only [Nat.zero_add, word]
    refine ⟨List.replicate (e-1) (bit p) ++ word (1-bit p) k es, ?_⟩
    rw [show k+e = k+(e-1+1) by omega, replicate_append, List.replicate_succ]
    simp [pre, List.append_assoc, show bit 0 = 1 by rfl]
  have h₂ : ∃ t, word 1 k (List.replicate p 0 ++ 0::0::fs) = pre ++ (1-bit p) :: t := by
    obtain ⟨t, ht⟩ := word_head (1-bit p) k 0 fs hk
    refine ⟨t, ?_⟩
    rw [show (1 : ℕ) = bit 0 by rfl, word_zeros]
    simp only [Nat.zero_add, word.eq_2 (bit p), Nat.add_zero, ht]
    simp [pre, List.append_assoc, show bit 0 = 1 by rfl]
  obtain ⟨s, hs⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  rw [hs, ht] at hl ⊢
  have hlen : s.length = t.length := by simpa using hl
  have hb : bit p = 0 ∨ bit p = 1 := by unfold bit; split <;> simp
  rcases hb with hb | hb
  · simp only [hb, Nat.sub_zero]
    apply value_lt_at _ _ _ _ hlen
    intro d hd
    apply word_binary (b := 1) (by decide) k (List.replicate p 0 ++ e::es)
    rw [hs]
    simp [hd]
  · simp only [hb, Nat.sub_self, Nat.one_ne_zero, if_false]
    apply value_lt_at _ _ _ _ hlen.symm
    intro d hd
    apply word_binary (b := 1) (by decide) k (List.replicate p 0 ++ 0::0::fs)
    rw [ht]
    simp [hd]

private theorem alt_compare (k p e m : ℕ) (es : List ℕ) (hk : 0 < k) (he : 0 < e)
    (hm : p+2 ≤ m)
    (hl : (word 1 k (List.replicate p 0 ++ e::es)).length =
      (word 1 k (List.replicate m 0)).length) :
    if bit p = 0 then
      value (word 1 k (List.replicate p 0 ++ e::es)) <
        value (word 1 k (List.replicate m 0))
    else
      value (word 1 k (List.replicate m 0)) <
        value (word 1 k (List.replicate p 0 ++ e::es)) := by
  rw [show m = p+(m-p-2+2) by omega, replicate_append,
    List.replicate_succ, List.replicate_succ] at hl ⊢
  exact compare_words _ _ _ _ _ hk he hl

private theorem word_head_of_ne_nil (k : ℕ) (es : List ℕ) (hk : 0 < k)
    (he : es ≠ []) : ∃ t, word 1 k es = 1 :: t := by
  cases es with
  | nil => contradiction
  | cons e es => exact word_head _ _ _ _ hk

private theorem word_A175046 (es : List ℕ) (he : es ≠ []) :
    A175046 (value (word 1 1 es)) = value (word 1 2 es) := by
  unfold A175046
  cases es with
  | nil => contradiction
  | cons e es => rw [word_value_digits 1 _ _ (by decide)]; unfold value; rw [dup_word (by decide)]

private theorem extra_map (i m j : ℕ) :
    word (bit i) 2 ((List.range' i m).map
      (fun a => if a % 2 = 1 ∧ a = j then 1 else 0)) =
      (List.range' i m).flatMap
        (fun a => if a % 2 = 0 then [1, 1] else if a = j then [0, 0, 0] else [0, 0]) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    simp only [List.range'_succ, List.map_cons, List.flatMap_cons, word, ← bit_succ, ih]
    by_cases hi : i % 2 = 0
    · simp [bit, hi]
    · have hi' : i % 2 = 1 := by omega
      by_cases hj : i = j
      · subst j; simp [bit, hi']
      · simp [bit, hi, hj]

private theorem map_all_zero (i m j : ℕ) (h : j < i ∨ i+m ≤ j) :
    (List.range' i m).map (fun a => if a % 2 = 1 ∧ a = j then 1 else 0) =
      List.replicate m 0 := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    have hij : i ≠ j := by omega
    simp [List.range'_succ, List.replicate_succ, hij, ih (i+1) (by omega)]

private theorem blocks_plain (m : ℕ) : word 1 2 (List.replicate m 0) = blocks m m := by
  rw [blocks, List.range_eq_range', ← extra_map, map_all_zero 0 m m (Or.inr (by omega))]
  rfl

private theorem blocks_extra (p q : ℕ) (hb : bit p = 0) :
    word 1 2 (List.replicate p 0 ++ 1 :: List.replicate q 0) =
      blocks (p+1+q) p := by
  have hp : p % 2 = 1 := by
    unfold bit at hb
    split at hb <;> omega
  rw [blocks, List.range_eq_range', ← extra_map,
    show p+1+q = p+(q+1) by omega, ← List.range'_append]
  simp [List.range'_succ, map_all_zero 0 p p (Or.inr (by omega)),
    map_all_zero (p+1) q p (Or.inl (by omega)), hp, show bit 0 = 1 by rfl]

private theorem record_word (es : List ℕ) (hes : es ≠ [])
    (hr : IsRecord (value (word 1 1 es))) :
    ∃ m j, 1 ≤ m ∧ word 1 2 es = blocks m j := by
  by_cases hz : es.sum = 0
  · have hm : 1 ≤ es.length := by cases es <;> simp_all
    exact ⟨es.length, es.length, hm, by
      conv_lhs => rw [zeros_of_sum_zero es hz]
      exact blocks_plain _⟩
  obtain ⟨p, e, t, rfl, he⟩ := first_extra es (by omega)
  let es := List.replicate p 0 ++ e :: t
  change IsRecord (value (word 1 1 es)) at hr
  have hs : es.sum = e + t.sum := by simp [es]
  have hlen : es.length = p + 1 + t.length := by simp [es]; omega
  let n := es.length + es.sum
  have hin : (word 1 1 es).length = n := by simp [word_length, n]
  have hout : (word 1 2 es).length = 2 * es.length + es.sum := word_length _ _ _
  have earlier (m : ℕ) (hm : 0 < m)
      (hlt : value (word 1 1 (List.replicate m 0)) < value (word 1 1 es)) :
      value (word 1 2 (List.replicate m 0)) < value (word 1 2 es) := by
    have hne : List.replicate m (0 : ℕ) ≠ [] := by simp; omega
    have hpos := value_pos (word_head_of_ne_nil 1 _ (by decide) hne)
    have h := hr.2 _ hpos hlt
    rwa [word_A175046 _ hne, word_A175046 _ hes] at h
  have altlen (k m : ℕ) : (word 1 k (List.replicate m 0)).length = k*m := by
    simp [word_length]
  by_cases hb : bit p = 0
  · by_cases hsum : es.sum = 1
    · have he' : e = 1 := by omega
      have ht : t.sum = 0 := by omega
      refine ⟨p+1+t.length, p, by omega, ?_⟩
      rw [he']
      conv_lhs => rw [zeros_of_sum_zero t ht]
      exact blocks_extra _ _ hb
    -- Two or more extra digits leave room for the shorter alternating input.
    · have hm : 0 < n-1 := by omega
      have hlt := value_lt_of_length (word_binary (b := 1) (by decide) 1 (List.replicate (n-1) 0))
        (word_head_of_ne_nil 1 _ (by decide) hes)
        (by rw [altlen, hin]; omega)
      have hrec := earlier (n-1) hm hlt
      have hout' : (word 1 2 (List.replicate (n-1) 0)).length = 2*(n-1) := altlen _ _
      rcases lt_or_eq_of_le (show (word 1 2 es).length ≤ 2*(n-1) by omega) with hlt | heq
      · have hne : List.replicate (n-1) (0 : ℕ) ≠ [] := by simp; omega
        exact False.elim ((not_lt_of_ge (value_lt_of_length
          (word_binary (b := 1) (by decide) 2 es)
          (word_head_of_ne_nil 2 _ (by decide) hne) (by omega)).le) hrec)
      · have hcmp := alt_compare 2 p e (n-1) t (by decide) he (by omega)
          (show (word 1 2 es).length = _ by omega)
        rw [if_pos hb] at hcmp
        exact False.elim (Nat.lt_asymm hrec hcmp)
  -- A repeated one makes the alternating input of the same length earlier.
  · have hm : 0 < n := by omega
    have hcmp := alt_compare 1 p e n t (by decide) he (by omega)
      (show (word 1 1 es).length = _ by rw [hin, altlen, one_mul])
    rw [if_neg hb] at hcmp
    have hrec := earlier n hm hcmp
    have hne : List.replicate n (0 : ℕ) ≠ [] := by simp; omega
    have hlt := value_lt_of_length (word_binary (b := 1) (by decide) 2 es)
      (word_head_of_ne_nil 2 _ (by decide) hne) (by rw [altlen]; omega)
    exact False.elim (Nat.lt_asymm hrec hlt)

end OMA.S_oeis_a319424

open OMA.S_oeis_a319424 in
theorem OMA.solution : type_of% @OMA.S_oeis_a319424.main := by
  intro n hr
  have hn : n ≠ 0 := by have := hr.1; omega
  have htail : (Nat.digits 2 n).reverse ≠ [] := by
    simpa using (Nat.digits_ne_nil_iff_ne_zero (b := 2)).mpr hn
  obtain ⟨c, s, hc⟩ := List.exists_cons_of_ne_nil htail
  have hcr := congrArg List.reverse hc
  simp at hcr
  have hc2 : c < 2 := Nat.digits_lt_base (by decide) (by rw [hcr]; simp)
  have hc0 := Nat.getLast_digit_ne_zero 2 hn
  have hc1 : c = 1 := by
    have h : (Nat.digits 2 n).getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn) = c := by
      simp [hcr]
    omega
  subst c
  obtain ⟨e, es, hw⟩ := encode s (b := 1) (by decide) (fun d hd =>
    Nat.digits_lt_base (by decide) (by rw [hcr]; simp [hd]))
  have hv : value (word 1 1 (e::es)) = n := by
    rw [value, hw, ← hc, List.reverse_reverse, Nat.ofDigits_digits]
  obtain ⟨m, j, hm, hb⟩ := record_word (e::es) (by simp) (hv ▸ hr)
  refine ⟨m, j, hm, ?_⟩
  rw [← hv, word_A175046 _ (by simp), word_value_digits _ _ _ (by decide),
    List.reverse_reverse, hb]
