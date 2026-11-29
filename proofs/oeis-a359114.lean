import OMAStatements.S_oeis_a359114

namespace OMA.P_oeis_a359114

open S_oeis_a359114

private def bits (n : ℕ) := (List.range' 1 n).flatMap bin

private theorem bits_succ (n : ℕ) : bits (n + 1) = bits n ++ bin (n + 1) := by
  simp [bits, List.range'_concat, Nat.add_comm]

private theorem ofDigits_eq_zero_of_sum_eq_zero (l : List ℕ) (h : l.sum = 0) :
    Nat.ofDigits 2 l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at h
    simp [Nat.ofDigits_cons, h.1, ih h.2]

private theorem bin_sum_pos {n : ℕ} (hn : 0 < n) : 0 < (bin n).sum := by
  by_contra! h
  have hz : (Nat.digits 2 n).sum = 0 := by
    simpa [bin] using Nat.eq_zero_of_le_zero h
  have := ofDigits_eq_zero_of_sum_eq_zero _ hz
  rw [Nat.ofDigits_digits] at this
  omega

private theorem bits_length (n : ℕ) : n ≤ (bits n).length := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bits_succ, List.length_append]
    have := List.length_pos_of_sum_pos (bin (n + 1)) (bin_sum_pos (show 0 < n + 1 by omega))
    omega

private theorem bits_sum (n : ℕ) : n ≤ (bits n).sum := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bits_succ, List.sum_append]
    have := bin_sum_pos (show 0 < n + 1 by omega)
    omega

private theorem bit_le_one {n x : ℕ} (hx : x ∈ bits n) : x ≤ 1 := by
  obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hx
  have := Nat.digits_lt_base (b := 2) (by decide) (List.mem_reverse.mp hk)
  omega

private theorem s_step (n : ℕ) : s n ≤ s (n + 1) ∧ s (n + 1) ≤ s n + 1 := by
  have hn : n < (bits (n + 1)).length := by
    have := bits_length (n + 1)
    omega
  have ht : (bits (n + 1)).take n = (bits n).take n := by
    rw [bits_succ, List.take_append_of_le_length (bits_length n)]
  have hb := bit_le_one (List.getElem_mem (l := bits (n + 1)) hn)
  have hs : s (n + 1) = s n + (bits (n + 1))[n] := by
    change (List.take (n + 1) (bits (n + 1))).sum = _
    rw [List.take_succ_eq_append_getElem hn, ht, List.sum_append]
    rfl
  omega

private theorem s_mono : Monotone s := monotone_nat_of_le_succ fun n => (s_step n).1

private theorem s_le (n : ℕ) : s n ≤ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have := (s_step n).2
    omega

private theorem bits_prefix (n : ℕ) : ∀ k, bits n <+: bits (n + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, bits_succ]
    exact ih.trans (List.prefix_append _ _)

/-- The prefix of length `(bits n).length` contains the first `n` binary expansions. -/
private theorem s_unbounded (n : ℕ) : ∃ j, n ≤ s j := by
  let j := (bits n).length
  have hp : bits n <+: bits j := by
    have hj := bits_length n
    simpa [Nat.add_sub_of_le (show n ≤ j from hj)] using bits_prefix n (j - n)
  obtain ⟨l, hl⟩ := hp
  have hs : s j = (bits n).sum := by
    change ((bits j).take j).sum = _
    rw [← hl, List.take_append_of_le_length (le_refl j), List.take_length]
  exact ⟨j, hs.symm ▸ bits_sum n⟩

private theorem s_hits (t : ℕ) : ∃ n, s n = t := by
  classical
  have h := s_unbounded t
  have hm := Nat.find_spec h
  refine ⟨Nat.find h, ?_⟩
  cases he : Nat.find h with
  | zero =>
    rw [he] at hm
    have h0 : s 0 = 0 := by decide
    omega
  | succ n =>
    have hn : ¬ t ≤ s n := Nat.find_min h (by omega)
    rw [he] at hm
    have hs := (s_step n).2
    omega

private theorem next_spec (l : List ℕ) {t : ℕ} (ht : 1 < t) :
    0 < next l t ∧ next l t ∉ l ∧ 1 < Nat.gcd (next l t) t := by
  change sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m t} ∈
    {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m t}
  apply Nat.sInf_mem
  let m := (l.sum + 1) * t
  have hm : l.sum < m := by
    dsimp [m]
    have h := Nat.mul_le_mul_left (l.sum + 1) (show 1 ≤ t by omega)
    rw [Nat.mul_one] at h
    omega
  refine ⟨m, by omega, fun h => ?_, ?_⟩
  · have := List.le_sum_of_mem h
    omega
  · have hd : t ∣ m := dvd_mul_left _ _
    simpa [Nat.gcd_eq_right hd] using ht

private theorem s_large (k : ℕ) : 1 < s (k + 2) := by
  have h : s 2 = 2 := by decide
  have := s_mono (show 2 ≤ k + 2 by omega)
  omega

private theorem terms_succ_spec (k : ℕ) :
    0 < next (terms k) (s (k + 2)) ∧ next (terms k) (s (k + 2)) ∉ terms k :=
  let h := next_spec (terms k) (s_large k)
  ⟨h.1, h.2.1⟩

private theorem mem_terms_mono {i j x : ℕ} (h : i ≤ j) (hx : x ∈ terms i) :
    x ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => exact hx
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

private theorem a_succ (k : ℕ) : a (k + 2) = next (terms k) (s (k + 2)) := rfl

private theorem a_mem_terms (k : ℕ) : a (k + 1) ∈ terms k := by
  cases k with
  | zero => simp [a, terms]
  | succ k => simp [a, terms]

private theorem a_pos {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => decide
    | succ k => exact (terms_succ_spec k).1

private theorem a_ne_of_lt {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hmem : a i ∈ terms k := by
    have h := a_mem_terms (i - 1)
    rw [Nat.sub_add_cancel hi] at h
    exact mem_terms_mono (by omega) h
  intro he
  rw [he, a_succ] at hmem
  exact (terms_succ_spec k).2 hmem

private theorem a_of_mem_terms {x k : ℕ} (hx : x ∈ terms k) :
    ∃ i, 1 ≤ i ∧ a i = x := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    simpa [terms, a, eq_comm] using hx
  | succ k ih =>
    rcases List.mem_cons.mp hx with h | h
    · exact ⟨k + 2, by omega, (a_succ k).trans h.symm⟩
    · exact ih h

private theorem all_in_terms {m : ℕ} (h : ∀ x, 0 < x → x < m → ∃ k, x ∈ terms k) :
    ∃ k, ∀ x, 0 < x → x < m → x ∈ terms k := by
  induction m with
  | zero => exact ⟨0, fun _ _ hlt => by omega⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ih (fun x hp hlt => h x hp (by omega))
    by_cases hp : 0 < m
    · obtain ⟨k, hk⟩ := h m hp (by omega)
      refine ⟨max j k, fun x hx hlt => ?_⟩
      by_cases he : x = m
      · exact he ▸ mem_terms_mono (le_max_right j k) hk
      · exact mem_terms_mono (le_max_left j k) (hj x hx (by omega))
    · exact ⟨0, fun x hx hlt => by omega⟩

/-- After the smaller positive integers have appeared, a multiple of `m`
forces the greedy choice of `m` if it is still unused. -/
private theorem appears (m : ℕ) (hm : 0 < m) : ∃ k, m ∈ terms k := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      exact ⟨0, by simp [terms]⟩
    by_contra! missing
    obtain ⟨j, hj⟩ := all_in_terms (fun x hp hlt => ih x hlt hp)
    obtain ⟨n, hn⟩ := s_hits (m * (j + 2))
    have hjn : j + 2 ≤ n := by
      have hs := s_le n
      have hmul : j + 2 ≤ m * (j + 2) := by
        simpa using Nat.mul_le_mul_right (j + 2) hm
      omega
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hd : m ∣ s (k + 2) := ⟨j + 2, hn⟩
    have hle : next (terms k) (s (k + 2)) ≤ m := by
      apply Nat.sInf_le
      exact ⟨hm, missing k, by rw [Nat.gcd_eq_left hd]; omega⟩
    have hs := terms_succ_spec k
    have he : next (terms k) (s (k + 2)) = m := by
      by_contra hne
      exact hs.2 (mem_terms_mono (by omega) (hj _ hs.1 (by omega)))
    exact missing (k + 1) (by rw [terms, he]; exact List.mem_cons_self)

theorem solution : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun n hn => a_pos hn, ?_, ?_⟩
  · intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact (a_ne_of_lt hi h he).elim
    · exact h
    · exact (a_ne_of_lt hj h he.symm).elim
  · intro m hm
    obtain ⟨k, hk⟩ := appears m hm
    obtain ⟨i, hi, he⟩ := a_of_mem_terms hk
    exact ⟨i, hi, he⟩

end OMA.P_oeis_a359114

theorem OMA.solution : type_of% @OMA.S_oeis_a359114.main := OMA.P_oeis_a359114.solution
