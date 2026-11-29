import OMAStatements.S_oeis_a285432
import Mathlib

/-!
# A285432: positions of 0 in the fixed point of 00 -> 001, 1 -> 000

**Tokens.** After its leading 00 the word is cut before every 1. The pieces are T2 = 100,
T5 = 100000 and T6 = 1000000 (codes 0, 1, 2). A pass maps a token, followed by a 1 or at the
end, to `img`. Moving five 0s from the end of each image to its front gives
`img t ++ 0⁵ = 0⁵ ++ flat (τ t)` with τ : T2 ↦ T5, T5 ↦ T2 T6, T6 ↦ T2 T2 T5. So
`step (00 ++ flat s) ++ 0⁵ = 00 ++ flat (T5 :: τ s)`. Each token holds one 1 and at least two 0s.

**The band.** The n-th 1 is at `3 + |flat (first n-1 tokens)| ≥ 3n`. If k 1s precede the n-th
0, at position b, then b = n + k and 3k ≤ b, so n ≤ b ≤ 3n/2.

**The limit.** λ = 1.76929… is the root of x³ = 2x + 2, and m₁ = λ² + λ is the mean token
length. `G x j = |flat τʲ(x)| - m₁ |τʲ(x)|` satisfies `G(j+2) = -λ G(j+1) - (λ²-2) G(j)`. A quadratic
form scales by λ² - 2 < 1.064², so `|G x j| ≤ 2.6 · 1.064^j`, while `|τʲ(x)| ≥ 1.75^j / 2.12`.
Since `R (L + k) = R L ++ τ^L (R k)`, every prefix p of the token sequence satisfies
`|g p| ≤ ε_L |p| + C_L` with `ε_L = 5.512 (1.064/1.75)^L → 0`. That gives a(n)/n → m₁/(m₁-1).
-/

namespace OMA.P285432

open OMA.S_oeis_a285432 Filter Topology

/-! ### One pass -/

lemma step_mono : ∀ (u t : List ℕ), step u <+: step (u ++ t)
  | [], _ => List.nil_prefix
  | [0], t => by
      rcases t with _ | ⟨b, t⟩
      · exact List.prefix_refl _
      · rcases b with _ | b
        · exact ⟨[0, 1] ++ step t, rfl⟩
        · exact ⟨step ((b + 1) :: t), rfl⟩
  | 0 :: 0 :: l, t => by
      obtain ⟨r, hr⟩ := step_mono l t
      exact ⟨r, by
        show 0 :: 0 :: 1 :: (step l ++ r) = 0 :: 0 :: 1 :: step (l ++ t)
        rw [hr]⟩
  | 0 :: (y + 1) :: l, t => by
      obtain ⟨r, hr⟩ := step_mono ((y + 1) :: l) t
      exact ⟨r, by
        show 0 :: (step ((y + 1) :: l) ++ r) = 0 :: step (((y + 1) :: l) ++ t)
        rw [hr]⟩
  | 1 :: l, t => by
      obtain ⟨r, hr⟩ := step_mono l t
      exact ⟨r, by
        show 0 :: 0 :: 0 :: (step l ++ r) = 0 :: 0 :: 0 :: step (l ++ t)
        rw [hr]⟩
  | (x + 2) :: l, t => by
      obtain ⟨r, hr⟩ := step_mono l t
      exact ⟨r, by
        show (x + 2) :: (step l ++ r) = (x + 2) :: step (l ++ t)
        rw [hr]⟩

lemma step_length : ∀ u : List ℕ, u.length ≤ (step u).length
  | [] => le_rfl
  | [0] => le_rfl
  | 0 :: 0 :: l => by
      have := step_length l
      show l.length + 1 + 1 ≤ (step l).length + 1 + 1 + 1
      omega
  | 0 :: (y + 1) :: l => by
      have := step_length ((y + 1) :: l)
      show ((y + 1) :: l).length + 1 ≤ (step ((y + 1) :: l)).length + 1
      omega
  | 1 :: l => by
      have := step_length l
      show l.length + 1 ≤ (step l).length + 1 + 1 + 1
      omega
  | (x + 2) :: l => by
      have := step_length l
      show l.length + 1 ≤ (step l).length + 1
      omega

lemma iter_head (n : ℕ) : ∃ l, iter n = 0 :: 0 :: l := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨1 :: step l, by show step (iter n) = _; rw [hl]; rfl⟩

lemma iter_length (n : ℕ) : n + 2 ≤ (iter n).length := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨l, hl⟩ := iter_head n
    have h1 := step_length l
    have h2 : (iter (n + 1)).length = (step l).length + 3 := by
      show (step (iter n)).length = _
      rw [hl]; rfl
    have h3 : (iter n).length = l.length + 2 := by rw [hl]; rfl
    omega

/-! ### Tokens -/

/-- The tokens T2 = 100, T5 = 100000, T6 = 1000000 (codes 0, 1, 2). -/
def tok : ℕ → List ℕ
  | 0 => [1, 0, 0]
  | 1 => [1, 0, 0, 0, 0, 0]
  | _ => [1, 0, 0, 0, 0, 0, 0]

/-- The pass over a token followed by a 1 or by nothing. -/
def img : ℕ → List ℕ
  | 0 => [0, 0, 0, 0, 0, 1]
  | 1 => [0, 0, 0, 0, 0, 1, 0, 0, 1, 0]
  | _ => [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1]

/-- τ : T2 ↦ T5, T5 ↦ T2 T6, T6 ↦ T2 T2 T5. -/
def tauT : ℕ → List ℕ
  | 0 => [1]
  | 1 => [0, 2]
  | _ => [0, 0, 1]

def flat (s : List ℕ) : List ℕ := s.flatMap tok

def tau (s : List ℕ) : List ℕ := s.flatMap tauT

def Z : List ℕ := [0, 0, 0, 0, 0]

lemma flat_cons (k : ℕ) (s : List ℕ) : flat (k :: s) = tok k ++ flat s := by simp [flat]

lemma flat_append (u v : List ℕ) : flat (u ++ v) = flat u ++ flat v := by simp [flat]

lemma tau_cons (k : ℕ) (s : List ℕ) : tau (k :: s) = tauT k ++ tau s := by simp [tau]

lemma tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by simp [tau]

lemma tau_single (k : ℕ) : tau [k] = tauT k := by simp [tau]

lemma flat_head (s : List ℕ) : flat s = [] ∨ ∃ y, flat s = 1 :: y := by
  rcases s with _ | ⟨k, s⟩
  · left; rfl
  · right
    rw [flat_cons]
    rcases k with _ | _ | k
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

lemma step_tok (k : ℕ) (y : List ℕ) (hy : y = [] ∨ ∃ y', y = 1 :: y') :
    step (tok k ++ y) = img k ++ step y := by
  rcases hy with rfl | ⟨y', rfl⟩
  · rcases k with _ | _ | k <;> rfl
  · rcases k with _ | _ | k <;> rfl

lemma step_flat (s : List ℕ) : step (flat s) = s.flatMap img := by
  induction s with
  | nil => rfl
  | cons k s ih => rw [flat_cons, step_tok k _ (flat_head s), ih, List.flatMap_cons]

lemma img_shift (k : ℕ) : img k ++ Z = Z ++ flat (tauT k) := by
  rcases k with _ | _ | k <;> rfl

lemma shift (s : List ℕ) : s.flatMap img ++ Z = Z ++ flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    rw [List.flatMap_cons, List.append_assoc, ih, ← List.append_assoc, img_shift, tau_cons,
      flat_append, List.append_assoc]

lemma tok_count (k : ℕ) : (tok k).count 1 = 1 := by
  rcases k with _ | _ | k <;> rfl

lemma count_flat (s : List ℕ) : (flat s).count 1 = s.length := by
  induction s with
  | nil => rfl
  | cons k s ih => rw [flat_cons, List.count_append, tok_count, ih, List.length_cons]; omega

lemma tok_length_three (k : ℕ) : 3 ≤ (tok k).length := by
  rcases k with _ | _ | k <;> simp [tok]

lemma flat_length_ge (s : List ℕ) : 3 * s.length ≤ (flat s).length := by
  induction s with
  | nil => simp [flat]
  | cons k s ih =>
    rw [flat_cons, List.length_append, List.length_cons]
    have := tok_length_three k
    omega

lemma tok_le_one (k : ℕ) : ∀ x ∈ tok k, x ≤ 1 := by
  rcases k with _ | _ | k <;> simp [tok]

lemma flat_le_one (s : List ℕ) : ∀ x ∈ flat s, x ≤ 1 := by
  intro x hx
  simp only [flat, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact tok_le_one k x hk

lemma tau_length_ge (s : List ℕ) : s.length ≤ (tau s).length := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    rw [tau_cons, List.length_append, List.length_cons]
    have : 1 ≤ (tauT k).length := by rcases k with _ | _ | k <;> simp [tauT]
    omega

lemma tau_length_le (s : List ℕ) : (tau s).length ≤ 3 * s.length := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    rw [tau_cons, List.length_append, List.length_cons]
    have : (tauT k).length ≤ 3 := by rcases k with _ | _ | k <;> simp [tauT]
    omega

lemma tauIter_append (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, tau_append, ih]

lemma tauIter_nil (n : ℕ) : tau^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma tauIter_length_le (n : ℕ) (s : List ℕ) : (tau^[n] s).length ≤ 3 ^ n * s.length := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (tau s)
    have h2 := tau_length_le s
    calc (tau^[n] (tau s)).length ≤ 3 ^ n * (tau s).length := h1
      _ ≤ 3 ^ n * (3 * s.length) := Nat.mul_le_mul_left _ h2
      _ = 3 ^ (n + 1) * s.length := by ring

/-! ### The iterates -/

/-- R k: the tokens T5 τ(T5) … τ^(k-1)(T5). -/
def R : ℕ → List ℕ
  | 0 => []
  | k + 1 => 1 :: tau (R k)

/-- V k: 00 followed by the word of the tokens R k. -/
def V (k : ℕ) : List ℕ := 0 :: 0 :: flat (R k)

lemma V_succ (k : ℕ) : step (V k) ++ Z = V (k + 1) := by
  show (0 :: 0 :: 1 :: step (flat (R k))) ++ Z = 0 :: 0 :: flat (1 :: tau (R k))
  rw [step_flat, flat_cons]
  show 0 :: 0 :: 1 :: ((R k).flatMap img ++ Z) = 0 :: 0 :: (tok 1 ++ flat (tau (R k)))
  rw [shift]
  rfl

lemma iter_prefix_V (k : ℕ) : iter k <+: V k := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    show step (iter k) <+: V (k + 1)
    rw [← V_succ, ← ht]
    exact (step_mono _ t).trans (List.prefix_append _ _)

lemma R_succ' (k : ℕ) : R (k + 1) = R k ++ tau^[k] [1] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    calc R (k + 1 + 1) = 1 :: tau (R k ++ tau^[k] [1]) := by rw [← ih]; rfl
      _ = (1 :: tau (R k)) ++ tau^[k + 1] [1] := by
        rw [tau_append, Function.iterate_succ_apply' tau k, List.cons_append]
      _ = R (k + 1) ++ tau^[k + 1] [1] := rfl

lemma R_add (L k : ℕ) : R (L + k) = R L ++ tau^[L] (R k) := by
  induction L with
  | zero => show R (0 + k) = [] ++ R k; rw [Nat.zero_add]; rfl
  | succ L ih =>
    rw [show L + 1 + k = (L + k) + 1 by ring]
    show 1 :: tau (R (L + k)) = (1 :: tau (R L)) ++ tau^[L + 1] (R k)
    rw [ih, tau_append, Function.iterate_succ_apply' tau L, List.cons_append]

lemma R_prefix_succ (k : ℕ) : R k <+: R (k + 1) := by
  rw [R_succ']; exact List.prefix_append _ _

lemma R_prefix {k k' : ℕ} (h : k ≤ k') : R k <+: R k' := by
  induction k', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k' _ ih => exact ih.trans (R_prefix_succ k')

lemma V_prefix {k k' : ℕ} (h : k ≤ k') : V k <+: V k' := by
  obtain ⟨t, ht⟩ := R_prefix h
  exact ⟨flat t, by simp only [V, ← ht, flat_append, List.cons_append]⟩

lemma R_length (k : ℕ) : k ≤ (R k).length := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    have := tau_length_ge (R k)
    show k + 1 ≤ (tau (R k)).length + 1
    omega

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma W_eq (k i : ℕ) (hi : i < (V k).length) : W i = (V k).getD i 0 := by
  have hl : i < (iter (i + 1)).length := by have := iter_length (i + 1); omega
  have hp := iter_prefix_V (i + 1)
  have hl' : i < (V (i + 1)).length := lt_of_lt_of_le hl hp.length_le
  unfold W
  rw [getD_prefix hp hl]
  rcases le_total (i + 1) k with h | h
  · exact getD_prefix (V_prefix h) hl'
  · exact (getD_prefix (V_prefix h) hi).symm

lemma W_le_one (i : ℕ) : W i ≤ 1 := by
  have hl : i < (V (i + 1)).length := by
    have := iter_length (i + 1); have := (iter_prefix_V (i + 1)).length_le; omega
  rw [W_eq (i + 1) i hl, List.getD_eq_getElem _ _ hl]
  have hm : (V (i + 1))[i] ∈ (0 :: 0 :: flat (R (i + 1))) := List.getElem_mem hl
  rcases List.mem_cons.1 hm with h | h
  · omega
  rcases List.mem_cons.1 h with h | h
  · omega
  exact flat_le_one _ _ h

lemma count_V (k N : ℕ) (hN : N ≤ (V k).length) :
    Nat.count (fun i => W i = 1) N = ((V k).take N).count 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hN' : N < (V k).length := by omega
    rw [Nat.count_succ, ih (by omega), List.take_add_one, List.count_append,
      W_eq k N hN', List.getElem?_eq_getElem hN', List.getD_eq_getElem _ _ hN']
    by_cases h : (V k)[N] = 1 <;> simp [h]

lemma split (k j : ℕ) (hj : j < (R k).length) :
    ∃ y rest, V k = (0 :: 0 :: flat ((R k).take j)) ++ (tok y ++ flat rest) := by
  obtain ⟨y, rest, hyr⟩ : ∃ y rest, (R k).drop j = y :: rest := by
    rcases h : (R k).drop j with _ | ⟨y, rest⟩
    · rw [List.drop_eq_nil_iff] at h; omega
    · exact ⟨y, rest, rfl⟩
  refine ⟨y, rest, ?_⟩
  rw [← flat_cons, ← hyr]
  simp only [V, List.cons_append, ← flat_append, List.take_append_drop]

lemma first_length (k j : ℕ) : (0 :: 0 :: flat ((R k).take j)).length =
    2 + (flat ((R k).take j)).length := by
  simp only [List.length_cons]; omega

lemma W_at_one (k j : ℕ) (hj : j < (R k).length) :
    W (2 + (flat ((R k).take j)).length) = 1 := by
  obtain ⟨y, rest, hs⟩ := split k j hj
  have hlen : 2 + (flat ((R k).take j)).length < (V k).length := by
    rw [hs, List.length_append, first_length, List.length_append]
    have := tok_length_three y
    omega
  rw [W_eq k _ hlen, hs, List.getD_append_right _ _ _ _ (by rw [first_length]), first_length,
    Nat.sub_self]
  rcases y with _ | _ | y <;> rfl

lemma W_after_one (k j : ℕ) (hj : j < (R k).length) :
    W (3 + (flat ((R k).take j)).length) = 0 := by
  obtain ⟨y, rest, hs⟩ := split k j hj
  have hlen : 3 + (flat ((R k).take j)).length < (V k).length := by
    rw [hs, List.length_append, first_length, List.length_append]
    have := tok_length_three y
    omega
  rw [W_eq k _ hlen, hs, List.getD_append_right _ _ _ _ (by rw [first_length]; omega),
    first_length,
    show 3 + (flat ((R k).take j)).length - (2 + (flat ((R k).take j)).length) = 1 by omega]
  rcases y with _ | _ | y <;> rfl

lemma nth_one (k j : ℕ) (hj : j < (R k).length) :
    Nat.nth (fun i => W i = 1) j = 2 + (flat ((R k).take j)).length := by
  obtain ⟨y, rest, hs⟩ := split k j hj
  have hlen : 2 + (flat ((R k).take j)).length < (V k).length := by
    rw [hs, List.length_append, first_length, List.length_append]
    have := tok_length_three y
    omega
  have hcount : Nat.count (fun i => W i = 1) (2 + (flat ((R k).take j)).length) = j := by
    rw [count_V k _ hlen.le, hs, List.take_left' (first_length k j), List.count_cons,
      List.count_cons, count_flat, List.length_take, min_eq_left hj.le]
    simp
  conv_lhs => rw [← hcount]
  exact Nat.nth_count (p := fun i => W i = 1) (W_at_one k j hj)

/-- The position, counted from 1, of the n-th 1 of the word (A285564). -/
noncomputable def aOne (n : ℕ) : ℕ := Nat.nth (fun i => W i = 1) (n - 1) + 1

lemma aOne_eq (n k : ℕ) (hk : n - 1 < (R k).length) :
    aOne n = 3 + (flat ((R k).take (n - 1))).length := by
  unfold aOne
  rw [nth_one k (n - 1) hk]
  omega

lemma aOne_ge (n : ℕ) (hn : 1 ≤ n) : 3 * n ≤ aOne n := by
  have hk : n - 1 < (R n).length := by have := R_length n; omega
  rw [aOne_eq n n hk]
  have h := flat_length_ge ((R n).take (n - 1))
  rw [List.length_take, min_eq_left (by omega)] at h
  omega

lemma zeros_infinite : (Set.ofPred (fun i => W i = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  have hk : B + 1 < (R (B + 2)).length := by have := R_length (B + 2); omega
  have hmem : 3 + (flat ((R (B + 2)).take (B + 1))).length ∈
      Set.ofPred (fun i => W i = 0) := W_after_one (B + 2) (B + 1) hk
  have h1 := hB hmem
  have h2 := flat_length_ge ((R (B + 2)).take (B + 1))
  rw [List.length_take, min_eq_left hk.le] at h2
  omega

lemma count_tf (N : ℕ) :
    Nat.count (fun i => W i = 1) N + Nat.count (fun i => W i = 0) N = N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.count_succ, Nat.count_succ]
    have := W_le_one N
    rcases Nat.lt_or_ge (W N) 1 with h | h
    · have h0 : W N = 0 := by omega
      simp [h0]; omega
    · have h1 : W N = 1 := by omega
      simp [h1]; omega

/-- The structure of the n-th 0: it is at position b = q + 1, and the k 1s before it satisfy
`k + n = b`, `aOne k ≤ b` (if k ≥ 1) and `b + 1 ≤ aOne (k + 1)`. -/
lemma zero_struct (n : ℕ) (hn : 1 ≤ n) :
    ∃ k, k + n = a n ∧ (1 ≤ k → aOne k ≤ a n) ∧ a n + 1 ≤ aOne (k + 1) := by
  have hqW : W (Nat.nth (fun i => W i = 0) (n - 1)) = 0 :=
    Nat.nth_mem_of_infinite zeros_infinite (n - 1)
  have hqc : Nat.count (fun i => W i = 0) (Nat.nth (fun i => W i = 0) (n - 1)) = n - 1 :=
    Nat.count_nth_of_infinite zeros_infinite (n - 1)
  set q := Nat.nth (fun i => W i = 0) (n - 1) with hq
  have hc0 : Nat.count (fun i => W i = 0) (q + 1) = n := by
    rw [Nat.count_succ, hqc]; simp [hqW]; omega
  have ha : a n = q + 1 := rfl
  refine ⟨Nat.count (fun i => W i = 1) (q + 1), ?_, ?_, ?_⟩
  · have := count_tf (q + 1); rw [hc0] at this; rw [ha]; exact this
  · intro hk
    have hlt : Nat.nth (fun i => W i = 1) (Nat.count (fun i => W i = 1) (q + 1) - 1) < q + 1 :=
      Nat.nth_lt_of_lt_count (by omega)
    unfold aOne; rw [ha]; omega
  · have hex : ∃ i, (fun i => W i = 1) i ∧ q + 1 ≤ i := by
      have hj : q + 1 < (R (q + 2)).length := by have := R_length (q + 2); omega
      refine ⟨_, W_at_one (q + 2) (q + 1) hj, ?_⟩
      have h2 := flat_length_ge ((R (q + 2)).take (q + 1))
      rw [List.length_take, min_eq_left hj.le] at h2
      omega
    have hle := Nat.le_nth_count' hex
    unfold aOne; rw [ha]; simp only [Nat.add_sub_cancel]; omega

/-! ### The real numbers -/

lemma lam_exists : ∃ x : ℝ, 1.769292 ≤ x ∧ x ≤ 1.769293 ∧ x ^ 3 - 2 * x - 2 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 3 - 2 * x - 2) (Set.Icc 1.769292 1.769293) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.769292 : ℝ) ≤ 1.769293 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 3 - 2 * x - 2) 1.769292)
      ((fun x : ℝ => x ^ 3 - 2 * x - 2) 1.769293) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The root 1.76929… of x³ = 2x + 2, the growth rate of the token morphism. -/
noncomputable def lam : ℝ := Classical.choose lam_exists

lemma lam_spec : 1.769292 ≤ lam ∧ lam ≤ 1.769293 ∧ lam ^ 3 - 2 * lam - 2 = 0 :=
  Classical.choose_spec lam_exists

/-- The mean token length, λ² + λ = 4.8996… -/
noncomputable def m1 : ℝ := lam ^ 2 + lam

lemma m1_bounds : 4.8996 ≤ m1 ∧ m1 ≤ 4.8998 := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  unfold m1
  constructor <;> nlinarith

/-- The discrepancy of a list of tokens. -/
noncomputable def g (s : List ℕ) : ℝ := ((flat s).length : ℝ) - m1 * s.length

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, flat_append, List.length_append]
  push_cast
  ring

lemma g_nil : g [] = 0 := by simp [g, flat]

lemma g_cons (k : ℕ) (s : List ℕ) : g (k :: s) = ((tok k).length - m1) + g s := by
  rw [show k :: s = [k] ++ s from rfl, g_append]
  simp [g, flat]

lemma tok_dev (k : ℕ) : |((tok k).length : ℝ) - m1| ≤ 2.2 := by
  obtain ⟨h1, h2⟩ := m1_bounds
  rw [abs_le]
  rcases k with _ | _ | k <;> norm_num [tok] <;> constructor <;> linarith

lemma g_trivial (s : List ℕ) : |g s| ≤ 2.2 * s.length := by
  induction s with
  | nil => simp [g_nil]
  | cons k s ih =>
    rw [g_cons, List.length_cons]
    push_cast
    calc |((tok k).length : ℝ) - m1 + g s| ≤ |((tok k).length : ℝ) - m1| + |g s| :=
          abs_add_le _ _
      _ ≤ 2.2 + 2.2 * s.length := add_le_add (tok_dev k) ih
      _ = 2.2 * (s.length + 1) := by ring

/-- `G x j = g (τʲ [x])`. -/
noncomputable def G (x j : ℕ) : ℝ := g (tau^[j] [x])

lemma G_zero (x : ℕ) : G x 0 = (tok x).length - m1 := by
  simp [G, g, flat]

lemma G0_succ (j : ℕ) : G 0 (j + 1) = G 1 j := by
  unfold G
  rw [Function.iterate_succ_apply, tau_single]
  rfl

lemma G1_succ (j : ℕ) : G 1 (j + 1) = G 0 j + G 2 j := by
  unfold G
  rw [Function.iterate_succ_apply, tau_single, show tauT 1 = [0] ++ [2] from rfl,
    tauIter_append, g_append]

lemma G2_succ (j : ℕ) : G 2 (j + 1) = G 0 j + G 0 j + G 1 j := by
  unfold G
  rw [Function.iterate_succ_apply, tau_single, show tauT 2 = [0] ++ [0] ++ [1] from rfl,
    tauIter_append, tauIter_append, g_append, g_append]

lemma G_big (x j : ℕ) : G (x + 2) j = G 2 j := by
  rcases j with _ | j
  · rw [G_zero, G_zero]; rfl
  · unfold G
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, tau_single, tau_single]
    rfl

lemma G_rec3 (x j : ℕ) (hx : x ≤ 2) : G x (j + 3) = 2 * G x (j + 1) + 2 * G x j := by
  have a0 : G 0 (j + 1) = G 1 j := G0_succ j
  have a1 : G 1 (j + 1) = G 0 j + G 2 j := G1_succ j
  have a2 : G 2 (j + 1) = G 0 j + G 0 j + G 1 j := G2_succ j
  have b0 : G 0 (j + 2) = G 1 (j + 1) := G0_succ (j + 1)
  have b1 : G 1 (j + 2) = G 0 (j + 1) + G 2 (j + 1) := G1_succ (j + 1)
  have b2 : G 2 (j + 2) = G 0 (j + 1) + G 0 (j + 1) + G 1 (j + 1) := G2_succ (j + 1)
  have c0 : G 0 (j + 3) = G 1 (j + 2) := G0_succ (j + 2)
  have c1 : G 1 (j + 3) = G 0 (j + 2) + G 2 (j + 2) := G1_succ (j + 2)
  have c2 : G 2 (j + 3) = G 0 (j + 2) + G 0 (j + 2) + G 1 (j + 2) := G2_succ (j + 2)
  interval_cases x <;> linarith

/-- `q = λ² - 2 = 2/λ`. -/
noncomputable def qq : ℝ := lam ^ 2 - 2

/-- The λ-component of `G x`, which vanishes. -/
noncomputable def hh (x j : ℕ) : ℝ := G x (j + 2) + lam * G x (j + 1) + qq * G x j

lemma hh_succ (x j : ℕ) (hx : x ≤ 2) : hh x (j + 1) = lam * hh x j := by
  have hE := lam_spec.2.2
  unfold hh qq
  rw [show j + 1 + 2 = j + 3 from rfl, show j + 1 + 1 = j + 2 from rfl, G_rec3 x j hx]
  linear_combination (-G x j) * hE

lemma Gz : G 0 0 = 3 - m1 ∧ G 1 0 = 6 - m1 ∧ G 2 0 = 7 - m1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [G_zero] <;> norm_num [tok]

lemma G_vals0 : G 0 0 = 3 - m1 ∧ G 0 1 = 6 - m1 ∧ G 0 2 = 10 - 2 * m1 := by
  obtain ⟨z0, z1, z2⟩ := Gz
  have a0 : G 0 1 = G 1 0 := G0_succ 0
  have a1 : G 1 1 = G 0 0 + G 2 0 := G1_succ 0
  have b0 : G 0 2 = G 1 1 := G0_succ 1
  refine ⟨z0, by linarith, by linarith⟩

lemma G_vals1 : G 1 0 = 6 - m1 ∧ G 1 1 = 10 - 2 * m1 ∧ G 1 2 = 18 - 4 * m1 := by
  obtain ⟨z0, z1, z2⟩ := Gz
  have a0 : G 0 1 = G 1 0 := G0_succ 0
  have a1 : G 1 1 = G 0 0 + G 2 0 := G1_succ 0
  have a2 : G 2 1 = G 0 0 + G 0 0 + G 1 0 := G2_succ 0
  have b1 : G 1 2 = G 0 1 + G 2 1 := G1_succ 1
  refine ⟨z1, by linarith, by linarith⟩

lemma G_vals2 : G 2 0 = 7 - m1 ∧ G 2 1 = 12 - 3 * m1 ∧ G 2 2 = 22 - 4 * m1 := by
  obtain ⟨z0, z1, z2⟩ := Gz
  have a0 : G 0 1 = G 1 0 := G0_succ 0
  have a1 : G 1 1 = G 0 0 + G 2 0 := G1_succ 0
  have a2 : G 2 1 = G 0 0 + G 0 0 + G 1 0 := G2_succ 0
  have b2 : G 2 2 = G 0 1 + G 0 1 + G 1 1 := G2_succ 1
  refine ⟨z2, by linarith, by linarith⟩

lemma hh_zero (x : ℕ) (hx : x ≤ 2) : hh x 0 = 0 := by
  have hE := lam_spec.2.2
  unfold hh qq
  rw [show (0 : ℕ) + 2 = 2 from rfl, show (0 : ℕ) + 1 = 1 from rfl]
  interval_cases x
  · obtain ⟨h0, h1, h2⟩ := G_vals0
    rw [h0, h1, h2]; unfold m1; linear_combination (-lam - 2) * hE
  · obtain ⟨h0, h1, h2⟩ := G_vals1
    rw [h0, h1, h2]; unfold m1; linear_combination (-lam - 3) * hE
  · obtain ⟨h0, h1, h2⟩ := G_vals2
    rw [h0, h1, h2]; unfold m1; linear_combination (-lam - 4) * hE

lemma G_rec2 (x j : ℕ) (hx : x ≤ 2) : G x (j + 2) = -lam * G x (j + 1) - qq * G x j := by
  have : hh x j = 0 := by
    induction j with
    | zero => exact hh_zero x hx
    | succ j ih => rw [hh_succ x j hx, ih, mul_zero]
  unfold hh at this
  linarith

/-- The quadratic form, which scales by `q`. -/
noncomputable def QF (x j : ℕ) : ℝ :=
  G x (j + 1) ^ 2 + lam * G x (j + 1) * G x j + qq * G x j ^ 2

lemma QF_eq (x j : ℕ) (hx : x ≤ 2) : QF x j = qq ^ j * QF x 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h : QF x (j + 1) = qq * QF x j := by
      unfold QF
      rw [show j + 1 + 1 = j + 2 from rfl, G_rec2 x j hx]
      ring
    rw [h, ih, pow_succ]; ring

lemma QF_zero_le (x : ℕ) (hx : x ≤ 2) : QF x 0 ≤ 2.25 := by
  obtain ⟨h1, h2, hE⟩ := lam_spec
  unfold QF qq
  rw [show (0 : ℕ) + 1 = 1 from rfl]
  interval_cases x
  · obtain ⟨g0, g1, -⟩ := G_vals0
    rw [g0, g1]; unfold m1
    have : (6 - (lam ^ 2 + lam)) ^ 2 + lam * (6 - (lam ^ 2 + lam)) * (3 - (lam ^ 2 + lam)) +
        (lam ^ 2 - 2) * (3 - (lam ^ 2 + lam)) ^ 2 = lam ^ 2 - 2 * lam + 2 := by
      linear_combination (lam ^ 3 + 3 * lam ^ 2 - 2 * lam - 8) * hE
    rw [this]; nlinarith
  · obtain ⟨g0, g1, -⟩ := G_vals1
    rw [g0, g1]; unfold m1
    have : (10 - 2 * (lam ^ 2 + lam)) ^ 2 + lam * (10 - 2 * (lam ^ 2 + lam)) * (6 - (lam ^ 2 + lam)) +
        (lam ^ 2 - 2) * (6 - (lam ^ 2 + lam)) ^ 2 = 2 * lam ^ 2 + 2 * lam - 8 := by
      linear_combination (lam ^ 3 + 4 * lam ^ 2 - 3 * lam - 18) * hE
    rw [this]; nlinarith
  · obtain ⟨g0, g1, -⟩ := G_vals2
    rw [g0, g1]; unfold m1
    have : (12 - 3 * (lam ^ 2 + lam)) ^ 2 + lam * (12 - 3 * (lam ^ 2 + lam)) * (7 - (lam ^ 2 + lam)) +
        (lam ^ 2 - 2) * (7 - (lam ^ 2 + lam)) ^ 2 = -7 * lam ^ 2 + 8 * lam + 10 := by
      linear_combination (lam ^ 3 + 5 * lam ^ 2 + 2 * lam - 18) * hE
    rw [this]; nlinarith

lemma G_bound_le2 (x j : ℕ) (hx : x ≤ 2) : |G x j| ≤ 2.6 * 1.064 ^ j := by
  obtain ⟨h1, h2, -⟩ := lam_spec
  have hq0 : 0 ≤ qq := by unfold qq; nlinarith
  have hq1 : qq ≤ 1.064 ^ 2 := by unfold qq; nlinarith
  have hd : 0.3477 ≤ qq - lam ^ 2 / 4 := by unfold qq; nlinarith
  have hsq : 0 ≤ (G x (j + 1) + lam / 2 * G x j) ^ 2 := sq_nonneg _
  have hQ : (qq - lam ^ 2 / 4) * G x j ^ 2 ≤ QF x j := by unfold QF; nlinarith
  have hpow : qq ^ j ≤ (1.064 ^ 2) ^ j := pow_le_pow_left₀ hq0 hq1 j
  have hQj : QF x j ≤ (1.064 ^ 2) ^ j * 2.25 := by
    rw [QF_eq x j hx]
    have h0 : 0 ≤ QF x 0 := by
      have h00 : (qq - lam ^ 2 / 4) * G x 0 ^ 2 ≤ QF x 0 := by
        unfold QF; nlinarith [sq_nonneg (G x (0 + 1) + lam / 2 * G x 0)]
      nlinarith [sq_nonneg (G x 0)]
    calc qq ^ j * QF x 0 ≤ (1.064 ^ 2) ^ j * QF x 0 := mul_le_mul_of_nonneg_right hpow h0
      _ ≤ (1.064 ^ 2) ^ j * 2.25 := mul_le_mul_of_nonneg_left (QF_zero_le x hx) (by positivity)
  have hG : G x j ^ 2 ≤ (2.6 * 1.064 ^ j) ^ 2 := by
    have hr : (2.6 * 1.064 ^ j : ℝ) ^ 2 = 6.76 * (1.064 ^ 2) ^ j := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]; norm_num
    rw [hr]
    have hpos : (0 : ℝ) ≤ (1.064 ^ 2) ^ j := by positivity
    have hg0 : 0 ≤ G x j ^ 2 := sq_nonneg _
    nlinarith
  exact abs_le_of_sq_le_sq hG (by positivity)

lemma G_bound (x j : ℕ) : |G x j| ≤ 2.6 * 1.064 ^ j := by
  rcases Nat.lt_or_ge x 3 with h | h
  · exact G_bound_le2 x j (by omega)
  · obtain ⟨y, rfl⟩ : ∃ y, x = y + 2 := ⟨x - 2, by omega⟩
    rw [G_big]; exact G_bound_le2 2 j le_rfl

/-! ### Growth and the level-L decomposition -/

/-- A sub-eigenvector: `Σ_{y ∈ τ x} v y ≥ 1.75 v x`. -/
noncomputable def vv : ℕ → ℝ
  | 0 => 1
  | 1 => 1.76
  | _ => 2.12

lemma N_lower (j : ℕ) : ∀ x, vv x * 1.75 ^ j / 2.12 ≤ ((tau^[j] [x]).length : ℝ) := by
  induction j with
  | zero =>
    intro x
    rcases x with _ | _ | x <;> simp [vv] <;> norm_num
  | succ j ih =>
    intro x
    rw [Function.iterate_succ_apply, tau_single]
    rcases x with _ | _ | x
    · have h1 := ih 1
      simp only [tauT]
      calc vv 0 * 1.75 ^ (j + 1) / 2.12 ≤ vv 1 * 1.75 ^ j / 2.12 := by
            have e : vv 1 * 1.75 ^ j / 2.12 - vv 0 * 1.75 ^ (j + 1) / 2.12 =
                0.01 * 1.75 ^ j / 2.12 := by simp only [vv]; ring
            have : (0 : ℝ) ≤ 0.01 * 1.75 ^ j / 2.12 := by positivity
            linarith
        _ ≤ _ := h1
    · have h0 := ih 0
      have h2 := ih 2
      rw [show tauT 1 = [0] ++ [2] from rfl, tauIter_append, List.length_append]
      push_cast
      calc vv 1 * 1.75 ^ (j + 1) / 2.12 ≤ vv 0 * 1.75 ^ j / 2.12 + vv 2 * 1.75 ^ j / 2.12 := by
            have e : vv 0 * 1.75 ^ j / 2.12 + vv 2 * 1.75 ^ j / 2.12 -
                vv 1 * 1.75 ^ (j + 1) / 2.12 = 0.04 * 1.75 ^ j / 2.12 := by simp only [vv]; ring
            have : (0 : ℝ) ≤ 0.04 * 1.75 ^ j / 2.12 := by positivity
            linarith
        _ ≤ _ := add_le_add h0 h2
    · have h0 := ih 0
      have h1 := ih 1
      rw [show tauT (x + 2) = [0] ++ [0] ++ [1] from rfl, tauIter_append, tauIter_append,
        List.length_append, List.length_append]
      push_cast
      calc vv (x + 2) * 1.75 ^ (j + 1) / 2.12 ≤
            vv 0 * 1.75 ^ j / 2.12 + vv 0 * 1.75 ^ j / 2.12 + vv 1 * 1.75 ^ j / 2.12 := by
            have e : vv 0 * 1.75 ^ j / 2.12 + vv 0 * 1.75 ^ j / 2.12 + vv 1 * 1.75 ^ j / 2.12 -
                vv (x + 2) * 1.75 ^ (j + 1) / 2.12 = 0.05 * 1.75 ^ j / 2.12 := by
              simp only [vv]; ring
            have : (0 : ℝ) ≤ 0.05 * 1.75 ^ j / 2.12 := by positivity
            linarith
        _ ≤ _ := add_le_add (add_le_add h0 h0) h1

lemma vv_ge (x : ℕ) : 1 ≤ vv x := by
  rcases x with _ | _ | x <;> simp [vv] <;> norm_num

lemma tauL_sum (L : ℕ) (u : List ℕ) :
    |g (tau^[L] u)| ≤ u.length * (2.6 * 1.064 ^ L) ∧
    (u.length : ℝ) * 1.75 ^ L / 2.12 ≤ ((tau^[L] u).length : ℝ) := by
  induction u with
  | nil => simp [tauIter_nil, g_nil]
  | cons y u ih =>
    rw [show y :: u = [y] ++ u from rfl, tauIter_append, g_append, List.length_append,
      List.length_append, List.length_singleton]
    have hG := G_bound y L
    unfold G at hG
    have hN := N_lower L y
    have hv := vv_ge y
    have hpos : (0 : ℝ) ≤ 1.75 ^ L := by positivity
    push_cast
    constructor
    · calc |g (tau^[L] [y]) + g (tau^[L] u)| ≤ |g (tau^[L] [y])| + |g (tau^[L] u)| :=
            abs_add_le _ _
        _ ≤ 2.6 * 1.064 ^ L + u.length * (2.6 * 1.064 ^ L) := add_le_add hG ih.1
        _ = (1 + u.length) * (2.6 * 1.064 ^ L) := by ring
    · have : 1.75 ^ L / 2.12 ≤ vv y * 1.75 ^ L / 2.12 := by
        apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
      have e : (1 + (u.length : ℝ)) * 1.75 ^ L / 2.12 =
          1.75 ^ L / 2.12 + u.length * 1.75 ^ L / 2.12 := by ring
      rw [e]
      linarith [ih.2, hN, this]

lemma prefix_tauL (L : ℕ) : ∀ (u p : List ℕ), p <+: tau^[L] u →
    ∃ i, ∃ p'', p = tau^[L] (u.take i) ++ p'' ∧ p''.length ≤ 3 ^ L := by
  intro u
  induction u with
  | nil =>
    intro p hp
    rw [tauIter_nil, List.prefix_nil] at hp
    exact ⟨0, [], by simp [hp, tauIter_nil], by simp⟩
  | cons y u ih =>
    intro p hp
    rw [show y :: u = [y] ++ u from rfl, tauIter_append] at hp
    rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append _ _) with h1 | h1
    · refine ⟨0, p, by simp [tauIter_nil], ?_⟩
      have := h1.length_le
      have := tauIter_length_le L [y]
      simp at this
      omega
    · obtain ⟨p1, rfl⟩ := h1
      have hp1 : p1 <+: tau^[L] u := (List.prefix_append_right_inj _).1 hp
      obtain ⟨i, p'', hpe, hl⟩ := ih p1 hp1
      refine ⟨i + 1, p'', ?_, hl⟩
      rw [hpe, show (y :: u).take (i + 1) = [y] ++ u.take i from rfl, tauIter_append,
        List.append_assoc]

/-- ε_L. -/
noncomputable def eps (L : ℕ) : ℝ := 2.6 * 2.12 * (1.064 / 1.75) ^ L

/-- C_L. -/
noncomputable def CC (L : ℕ) : ℝ := 2.2 * (R L).length + 2.2 * 3 ^ L

lemma eps_nonneg (L : ℕ) : 0 ≤ eps L := by unfold eps; positivity

lemma main_bound (L K : ℕ) (p : List ℕ) (hp : p <+: R K) :
    |g p| ≤ eps L * p.length + CC L := by
  have hp' : p <+: R (L + K) := hp.trans (R_prefix (by omega))
  rw [R_add] at hp'
  have hC : 0 ≤ CC L := by unfold CC; positivity
  rcases List.prefix_or_prefix_of_prefix hp' (List.prefix_append _ _) with h1 | h1
  · have := g_trivial p
    have hl : (p.length : ℝ) ≤ (R L).length := by exact_mod_cast h1.length_le
    have he := eps_nonneg L
    have : (0 : ℝ) ≤ eps L * p.length := by positivity
    unfold CC
    have : (0 : ℝ) ≤ 2.2 * 3 ^ L := by positivity
    nlinarith
  · obtain ⟨p1, rfl⟩ := h1
    have hp1 : p1 <+: tau^[L] (R K) := (List.prefix_append_right_inj _).1 hp'
    obtain ⟨i, p'', rfl, hl⟩ := prefix_tauL L (R K) p1 hp1
    set u := (R K).take i
    obtain ⟨hgu, hNu⟩ := tauL_sum L u
    rw [g_append, g_append]
    have hRL := g_trivial (R L)
    have hpp := g_trivial p''
    have hl' : (p''.length : ℝ) ≤ 3 ^ L := by exact_mod_cast hl
    have hlen : ((tau^[L] u).length : ℝ) ≤ ((R L ++ (tau^[L] u ++ p'')).length : ℝ) := by
      simp only [List.length_append]; push_cast
      have : (0 : ℝ) ≤ (R L).length := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ p''.length := Nat.cast_nonneg _
      linarith
    -- |g (τ^L u)| ≤ |u| 2.6·1.064^L ≤ ε_L |τ^L u|
    have hkey : |g (tau^[L] u)| ≤ eps L * ((tau^[L] u).length : ℝ) := by
      have h175 : (0 : ℝ) < 1.75 ^ L := by positivity
      have hu : (u.length : ℝ) ≤ ((tau^[L] u).length : ℝ) * 2.12 / 1.75 ^ L := by
        rw [le_div_iff₀ h175]
        have h := hNu
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2.12)] at h
        linarith
      calc |g (tau^[L] u)| ≤ u.length * (2.6 * 1.064 ^ L) := hgu
        _ ≤ ((tau^[L] u).length : ℝ) * 2.12 / 1.75 ^ L * (2.6 * 1.064 ^ L) :=
          mul_le_mul_of_nonneg_right hu (by positivity)
        _ = eps L * ((tau^[L] u).length : ℝ) := by
          unfold eps; rw [div_pow]; field_simp
    calc |g (R L) + (g (tau^[L] u) + g p'')|
        ≤ |g (R L)| + (|g (tau^[L] u)| + |g p''|) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ 2.2 * (R L).length + (eps L * ((tau^[L] u).length : ℝ) + 2.2 * p''.length) :=
          add_le_add hRL (add_le_add hkey hpp)
      _ ≤ eps L * ((R L ++ (tau^[L] u ++ p'')).length : ℝ) + CC L := by
          unfold CC
          have he := eps_nonneg L
          have h1 := mul_le_mul_of_nonneg_left hlen he
          linarith

lemma aOne_dev (L n : ℕ) (hn : 1 ≤ n) :
    |(aOne n : ℝ) - m1 * n| ≤ eps L * n + CC L + 1.9 := by
  have hk : n - 1 < (R n).length := by have := R_length n; omega
  rw [aOne_eq n n hk]
  have hb := main_bound L n _ (List.take_prefix (n - 1) (R n))
  have hlen : ((R n).take (n - 1)).length = n - 1 := by
    rw [List.length_take]; omega
  rw [hlen] at hb
  have he : (((3 + (flat ((R n).take (n - 1))).length : ℕ) : ℝ) - m1 * n) =
      3 - m1 + g ((R n).take (n - 1)) := by
    simp only [g, hlen]
    rw [Nat.cast_sub hn]
    push_cast
    ring
  rw [he]
  obtain ⟨h1, h2⟩ := m1_bounds
  have h3 : |3 - m1| ≤ 1.9 := by rw [abs_le]; constructor <;> linarith
  have hn1 : ((n - 1 : ℕ) : ℝ) ≤ n := by rw [Nat.cast_sub hn]; simp
  have hep := eps_nonneg L
  calc |3 - m1 + g ((R n).take (n - 1))| ≤ |3 - m1| + |g ((R n).take (n - 1))| := abs_add_le _ _
    _ ≤ 1.9 + (eps L * ((n - 1 : ℕ) : ℝ) + CC L) := add_le_add h3 hb
    _ ≤ eps L * n + CC L + 1.9 := by nlinarith

/-- The n-th 0 is within `ε n + C' + 5` of `z n`, for ε = ε_L ≤ 1. -/
lemma zero_dev (L n : ℕ) (hn : 1 ≤ n) (hL : eps L ≤ 1) :
    |(a n : ℝ) - m1 / (m1 - 1) * n| ≤ eps L * n + (CC L + 1.9) + 5 := by
  obtain ⟨k, hkn, hlow, hup⟩ := zero_struct n hn
  obtain ⟨h1, h2⟩ := m1_bounds
  have hpos : 0 < m1 - 1 := by linarith
  set ε := eps L with hε
  set C := CC L + 1.9 with hCdef
  have hε0 : 0 ≤ ε := eps_nonneg L
  have hC0 : 0 ≤ C := by rw [hCdef]; unfold CC; positivity
  set b : ℝ := (a n : ℝ) with hb
  have hkR : (k : ℝ) = b - n := by
    have : ((k + n : ℕ) : ℝ) = (a n : ℝ) := by rw [hkn]
    push_cast at this; rw [hb]; linarith
  -- lower relation: (m1 - ε) k - C ≤ b
  have hL1 : (m1 - ε) * k - C ≤ b := by
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · rw [h0]; simp; rw [hb]; have : (0 : ℝ) ≤ (a n : ℝ) := Nat.cast_nonneg _; linarith
    · have hd := aOne_dev L k hk
      have hle : (aOne k : ℝ) ≤ b := by rw [hb]; exact_mod_cast hlow hk
      rw [abs_le] at hd
      linarith [hd.1]
  -- upper relation: b + 1 ≤ (m1 + ε) (k + 1) + C
  have hU1 : b + 1 ≤ (m1 + ε) * (k + 1) + C := by
    have hd := aOne_dev L (k + 1) (by omega)
    have hle : b + 1 ≤ (aOne (k + 1) : ℝ) := by rw [hb]; exact_mod_cast hup
    rw [abs_le] at hd
    push_cast at hd
    linarith [hd.2]
  rw [hkR] at hL1 hU1
  have hz : (m1 - 1) * (m1 / (m1 - 1)) = m1 := by field_simp
  set z := m1 / (m1 - 1) with hzdef
  have hz1 : z - 1 ≤ 1 := by
    rw [hzdef, div_sub_one (ne_of_gt hpos), div_le_one hpos]; linarith
  have hz1' : 0 ≤ z - 1 := by
    rw [hzdef, div_sub_one (ne_of_gt hpos)]; apply div_nonneg <;> linarith
  set D := b - z * n with hD
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- (m1 - 1 - ε) D ≤ ε n (z - 1) + C
  have hA : (m1 - 1 - ε) * D ≤ ε * n * (z - 1) + C := by
    rw [hD]; nlinarith
  -- (m1 - 1 + ε) D ≥ -(ε n (z - 1) + m1 + ε + C - 1)
  have hB : -(ε * n * (z - 1) + (m1 + ε + C - 1)) ≤ (m1 - 1 + ε) * D := by
    rw [hD]; nlinarith
  rw [abs_le]
  have hεn : 0 ≤ ε * n := by positivity
  constructor
  · by_contra hc
    push Not at hc
    -- D < -(ε n + C + 5) < 0
    have hD0 : D < 0 := by linarith
    nlinarith
  · by_contra hc
    push Not at hc
    have hD0 : 0 < D := by linarith
    nlinarith

lemma eps_tendsto : Tendsto eps atTop (𝓝 0) := by
  unfold eps
  have h : Tendsto (fun L : ℕ => (1.064 / 1.75 : ℝ) ^ L) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using h.const_mul (2.6 * 2.12)

lemma a_bounds (n : ℕ) (hn : 1 ≤ n) : (n : ℝ) ≤ a n ∧ (a n : ℝ) ≤ 1.5 * n := by
  obtain ⟨k, hkn, hlow, -⟩ := zero_struct n hn
  rcases Nat.eq_zero_or_pos k with h0 | hk
  · rw [h0] at hkn
    have : a n = n := by omega
    rw [this]; constructor <;> push_cast <;> nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · have h3 := aOne_ge k hk
    have h4 := hlow hk
    have h5 : 2 * a n ≤ 3 * n := by omega
    have h6 : n ≤ a n := by omega
    constructor
    · exact_mod_cast h6
    · have : (2 * a n : ℝ) ≤ 3 * n := by exact_mod_cast h5
      linarith

theorem main' : ∃ m : ℝ, (1.25 ≤ m ∧ m < 1.26) ∧
    Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (𝓝 m) ∧
    ∀ n : ℕ, 1 ≤ n → -1 < (a n : ℝ) / n - m ∧ (a n : ℝ) / n - m < 1 := by
  obtain ⟨hm1, hm2⟩ := m1_bounds
  have hpos : 0 < m1 - 1 := by linarith
  have hz1 : 1.25 ≤ m1 / (m1 - 1) := by rw [le_div_iff₀ hpos]; linarith
  have hz2 : m1 / (m1 - 1) < 1.26 := by rw [div_lt_iff₀ hpos]; linarith
  refine ⟨m1 / (m1 - 1), ⟨hz1, hz2⟩, ?_, ?_⟩
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    -- choose L with ε_L < min (δ/2) 1
    have hev := (eps_tendsto.eventually (gt_mem_nhds (show (0 : ℝ) < min (δ / 2) 1 by
      positivity)))
    obtain ⟨L, hL⟩ := hev.exists
    have hL1 : eps L ≤ 1 := le_of_lt (lt_of_lt_of_le hL (min_le_right _ _))
    have hL2 : eps L < δ / 2 := lt_of_lt_of_le hL (min_le_left _ _)
    set C' := CC L + 1.9 + 5 with hC'
    have hC0 : 0 ≤ C' := by rw [hC']; unfold CC; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * C' / δ)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hnN : (N : ℝ) + 1 ≤ n := by exact_mod_cast hn
    have hd := zero_dev L n hn1 hL1
    rw [Real.dist_eq, show (a n : ℝ) / n - m1 / (m1 - 1) = ((a n : ℝ) - m1 / (m1 - 1) * n) / n by
      field_simp, abs_div, abs_of_pos hn']
    rw [div_lt_iff₀ hn']
    have : C' < δ / 2 * n := by
      have h2 : 2 * C' / δ < n := by linarith
      rw [div_lt_iff₀ hδ] at h2
      linarith
    have hεn : eps L * n < δ / 2 * n := by nlinarith
    calc |(a n : ℝ) - m1 / (m1 - 1) * n| ≤ eps L * n + (CC L + 1.9) + 5 := hd
      _ = eps L * n + C' := by rw [hC']; ring
      _ < δ / 2 * n + δ / 2 * n := by linarith
      _ = δ * n := by ring
  · intro n hn
    obtain ⟨h1, h2⟩ := a_bounds n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hr1 : 1 ≤ (a n : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
    have hr2 : (a n : ℝ) / n ≤ 1.5 := by rw [div_le_iff₀ hn']; linarith
    constructor <;> linarith

end OMA.P285432

theorem OMA.solution : type_of% @OMA.S_oeis_a285432.main := OMA.P285432.main'
