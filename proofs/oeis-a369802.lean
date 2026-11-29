import OMAStatements.S_oeis_a369802

namespace A369802Aux
open OMA.S_oeis_a369802

def inv : List ℕ → ℕ
  | [] => 0
  | j :: rest => (rest.filter (fun i => j > i)).length + inv rest

theorem a_eq (n : ℕ) : a369802 n = inv (eytzingerOrder n 1) := by
  unfold a369802
  generalize eytzingerOrder n 1 = l
  induction l with
  | nil => simp [inv]
  | cons a l ih => simp [inv, ih]

theorem inv_insert (x : ℕ) (B : List ℕ) (hB : ∀ y ∈ B, y < x) :
    ∀ A : List ℕ, (∀ y ∈ A, y < x) → inv (A ++ [x] ++ B) = inv (A ++ B) + B.length := by
  intro A
  induction A with
  | nil =>
    intro _
    simp only [List.nil_append, List.singleton_append, inv]
    rw [List.filter_eq_self.mpr (by intro y hy; simpa using hB y hy)]
    omega
  | cons a A ih =>
    intro hA
    have ha : a < x := hA a (by simp)
    have h' := ih (fun y hy => hA y (by simp [hy]))
    simp only [List.cons_append, inv] at h' ⊢
    have : (List.filter (fun i => decide (a > i)) (A ++ [x] ++ B)).length
        = (List.filter (fun i => decide (a > i)) (A ++ B)).length := by
      simp [List.filter_append, show ¬ x < a by omega]
    rw [this, h']
    omega

theorem eO_empty (n j : ℕ) (h : n < j) : eytzingerOrder n j = [] := by
  rw [eytzingerOrder, dif_neg (by omega)]

theorem eO_unfold (n j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    eytzingerOrder n j = eytzingerOrder n (2 * j) ++ [j] ++ eytzingerOrder n (2 * j + 1) := by
  rw [eytzingerOrder, dif_pos ⟨h1, h2⟩]

theorem eO_mem (n : ℕ) : ∀ N j, n + 1 - j ≤ N → ∀ x ∈ eytzingerOrder n j, x ≤ n := by
  intro N
  induction N with
  | zero =>
    intro j hj x hx
    rw [eO_empty n j (by omega)] at hx
    simp at hx
  | succ N ih =>
    intro j hj x hx
    by_cases h : 1 ≤ j ∧ j ≤ n
    · rw [eO_unfold n j h.1 h.2] at hx
      simp only [List.append_assoc, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx | hx
      · exact ih (2 * j) (by omega) x hx
      · omega
      · exact ih (2 * j + 1) (by omega) x hx
    · rw [eytzingerOrder, dif_neg h] at hx
      simp at hx

theorem eO_same (n : ℕ) : ∀ e j, 1 ≤ j → (j + 1) * 2 ^ e ≤ 2 * n → n < j * 2 ^ e →
    eytzingerOrder n j = eytzingerOrder (n - 1) j := by
  intro e
  induction e with
  | zero =>
    intro j _ _ h2
    simp at h2
    rw [eO_empty n j h2, eO_empty (n - 1) j (by omega)]
  | succ e ih =>
    intro j hj h1 h2
    have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hjn : j + 1 ≤ n := by
      rw [pow_succ] at h1; nlinarith
    rw [eO_unfold n j hj (by omega), eO_unfold (n - 1) j hj (by omega)]
    rw [ih (2 * j) (by omega) (by rw [pow_succ] at h1; nlinarith) (by rw [pow_succ] at h2; nlinarith),
      ih (2 * j + 1) (by omega) (by rw [pow_succ] at h1; nlinarith) (by rw [pow_succ] at h2; nlinarith)]

theorem eO_len (n : ℕ) : ∀ e j, 1 ≤ j → (j + 1) * 2 ^ e ≤ 2 * (n + 1) → n < j * 2 ^ e →
    (eytzingerOrder n j).length = 2 ^ e - 1 := by
  intro e
  induction e with
  | zero =>
    intro j _ _ h2
    simp at h2
    rw [eO_empty n j h2]; simp
  | succ e ih =>
    intro j hj h1 h2
    have hp : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    have hjn : j ≤ n := by
      rw [pow_succ] at h1; nlinarith
    rw [eO_unfold n j hj hjn]
    simp only [List.length_append, List.length_singleton]
    rw [ih (2 * j) (by omega) (by rw [pow_succ] at h1; nlinarith) (by rw [pow_succ] at h2; nlinarith),
      ih (2 * j + 1) (by omega) (by rw [pow_succ] at h1; nlinarith) (by rw [pow_succ] at h2; nlinarith)]
    rw [pow_succ]; omega

theorem eO_ins : ∀ d k t n, 1 ≤ k → t < 2 ^ d → n = k * 2 ^ d + t →
    ∃ A B, eytzingerOrder n k = A ++ [n] ++ B ∧ eytzingerOrder (n - 1) k = A ++ B ∧
      B.length = 2 ^ d - 1 - t := by
  intro d
  induction d with
  | zero =>
    intro k t n hk ht hn
    simp at ht hn
    subst ht; subst hn
    refine ⟨[], [], ?_, ?_, ?_⟩
    · rw [eO_unfold _ _ hk le_rfl, eO_empty _ _ (by omega), eO_empty _ _ (by omega)]
    · rw [eO_empty _ _ (by omega)]; simp
    · simp
  | succ d ih =>
    intro k t n hk ht hn
    have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    rw [h2] at ht hn
    have hkn : k + 1 ≤ n := by nlinarith
    rw [eO_unfold n k hk (by omega), eO_unfold (n - 1) k hk (by omega)]
    by_cases hlt : t < 2 ^ d
    · obtain ⟨A, B, h1, h1', hB⟩ := ih (2 * k) t n (by omega) hlt (by rw [hn]; ring)
      have hs := eO_same n d (2 * k + 1) (by omega) (by nlinarith) (by nlinarith)
      have hl := eO_len n d (2 * k + 1) (by omega) (by nlinarith) (by nlinarith)
      refine ⟨A, B ++ [k] ++ eytzingerOrder n (2 * k + 1), ?_, ?_, ?_⟩
      · rw [h1]; simp
      · rw [h1', ← hs]; simp
      · simp only [List.length_append, List.length_singleton, hl, hB]
        rw [h2]; omega
    · obtain ⟨A, B, h1, h1', hB⟩ := ih (2 * k + 1) (t - 2 ^ d) n (by omega) (by omega)
        (by have := Nat.sub_add_cancel (not_lt.mp hlt); rw [hn]; linarith)
      have hs := eO_same n (d + 1) (2 * k) (by omega) (by rw [h2]; nlinarith) (by rw [h2]; nlinarith)
      refine ⟨eytzingerOrder n (2 * k) ++ [k] ++ A, B, ?_, ?_, ?_⟩
      · rw [h1]; simp
      · rw [h1', ← hs]; simp
      · rw [hB, h2]; omega

theorem a261693_closed : ∀ k, 1 ≤ k → a261693 k + 2 * k + 1 = 2 ^ (Nat.log 2 k + 2) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rw [a261693]
    split_ifs with h
    · obtain ⟨m, hm⟩ := h
      rw [hm, Nat.log_pow (by norm_num)]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_add]; omega
    · have hk1 : 1 ≤ k := by
        by_contra h0
        exact h ⟨0, by omega⟩
      have ih' := ih hk1
      have hl : Nat.log 2 (k + 1) = Nat.log 2 k := by
        apply le_antisymm _ (Nat.log_mono_right (by omega))
        have h3 := Nat.pow_log_le_self 2 (show k + 1 ≠ 0 by omega)
        have h4 : 2 ^ Nat.log 2 (k + 1) ≠ k + 1 := fun e => h ⟨_, e.symm⟩
        exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      have h5 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (k + 1)
      have h4 : 2 ^ Nat.log 2 (k + 1) ≠ k + 1 := fun e => h ⟨_, e.symm⟩
      rw [hl] at h5 h4 ⊢
      have h6 : 2 ^ (Nat.log 2 k + 1) ≠ k + 1 := fun e => h ⟨_, e.symm⟩
      rw [pow_succ] at h5 h6
      rw [pow_add] at ih' ⊢
      omega

theorem key : ∀ n, 2 * inv (eytzingerOrder n 1) + n = a261692 n := by
  intro n
  induction n with
  | zero => rw [eO_empty 0 1 (by omega)]; simp [inv, a261692]
  | succ n ih =>
    have hm1 := Nat.pow_log_le_self 2 (show n + 1 ≠ 0 by omega)
    have hm2 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 1)
    obtain ⟨A, B, h1, h1', hB⟩ := eO_ins (Nat.log 2 (n + 1)) 1 (n + 1 - 2 ^ Nat.log 2 (n + 1))
      (n + 1) le_rfl (by rw [pow_succ] at hm2; omega) (by omega)
    have hmem : ∀ y ∈ A ++ B, y < n + 1 := by
      intro y hy
      rw [← h1'] at hy
      have := eO_mem (n + 1 - 1) (n + 1) 1 (by omega) y hy
      omega
    have hins := inv_insert (n + 1) B (fun y hy => hmem y (by simp [hy])) A
      (fun y hy => hmem y (by simp [hy]))
    rw [h1, hins, ← h1']
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [a261692, Finset.sum_Icc_succ_top (by omega), ← a261692, ← ih]
    have hc := a261693_closed (n + 1) (by omega)
    rw [pow_add] at hc
    rw [pow_succ] at hm2
    rw [hB]
    omega

end A369802Aux

open A369802Aux in
open OMA.S_oeis_a369802 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369802.main := by
  intro n
  have h := key n
  rw [a_eq]
  omega

-- The statement statements/oeis-a369802.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
